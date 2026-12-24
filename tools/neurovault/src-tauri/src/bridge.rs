use crate::ai::scrub_pii;
use crate::ledger::{secure_file, NewEntry, SpeakerRole, VaultStore};
use crate::living::sync_living_files;
use crate::mcp::{McpServer, RpcRequest};
use crate::noether_bridge::translate_noether;
use crate::ots::stamp_vault_merkle_root;
use axum::{
    extract::{Path as AxumPath, State},
    http::{HeaderMap, StatusCode},
    response::sse::{Event as SseEvent, KeepAlive, Sse},
    routing::{get, post},
    Json, Router,
};
use rand::RngCore;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::convert::Infallible;
use std::fs;
use std::net::SocketAddr;
use std::sync::Arc;
use tower_http::cors::{Any, CorsLayer};

#[derive(Clone)]
pub struct BridgeState {
    pub store: VaultStore,
    pub mcp: McpServer,
    pub bearer_token: String,
}

/// Load or generate a per-install 32-byte random bearer token with 0600 permissions.
pub fn load_or_create_token(store: &VaultStore) -> Result<String, String> {
    let tok_path = store.data_dir().join("bridge.token");
    if tok_path.exists() {
        let existing = fs::read_to_string(&tok_path).map_err(|e| e.to_string())?;
        let trimmed = existing.trim().to_string();
        if !trimmed.is_empty() {
            return Ok(trimmed);
        }
    }
    let mut bytes = [0u8; 32];
    rand::thread_rng().fill_bytes(&mut bytes);
    let token = hex::encode(bytes);
    fs::write(&tok_path, &token).map_err(|e| e.to_string())?;
    let _ = secure_file(&tok_path);
    Ok(token)
}

fn check_auth(headers: &HeaderMap, expected: &str) -> Result<(), (StatusCode, Json<Value>)> {
    let auth = headers
        .get("authorization")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    if auth == format!("Bearer {}", expected) {
        Ok(())
    } else {
        Err((
            StatusCode::UNAUTHORIZED,
            Json(json!({ "error": "invalid or missing localhost bearer token" })),
        ))
    }
}

#[derive(Debug, Deserialize)]
struct CapturePayload {
    speaker_role: String,
    source: String,
    title: String,
    content: String,
    #[serde(default)]
    tags: Vec<String>,
}

async fn handle_capture(
    State(st): State<Arc<BridgeState>>,
    headers: HeaderMap,
    Json(p): Json<CapturePayload>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    check_auth(&headers, &st.bearer_token)?;
    let role = SpeakerRole::parse(&p.speaker_role)
        .map_err(|e| (StatusCode::BAD_REQUEST, Json(json!({ "error": e }))))?;
    let entry = st
        .store
        .append_entry(NewEntry {
            speaker_role: role,
            source: p.source,
            title: p.title,
            content: p.content,
            parent_version_id: None,
            tags: p.tags,
            lobe_id: None,
            timestamp_utc: None,
        })
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    let _ = sync_living_files(&st.store);
    Ok(Json(json!({ "ok": true, "entry": entry })))
}

async fn handle_graph(State(st): State<Arc<BridgeState>>) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let entries = st
        .store
        .list_all_entries()
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    let edges = st
        .store
        .list_edges()
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    let (traces, active, profile) = st
        .store
        .with_conn(|c| {
            let tr = crate::neuro_gate::load_all_traces(c)?;
            let act = crate::attention::top_active(c, crate::attention::DEFAULT_SPACE, 256, crate::attention::now_ms())?;
            let prof = crate::neuro_gate::load_profile(c)?;
            Ok((tr, act, prof))
        })
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;

    let mut attn_map = std::collections::BTreeMap::new();
    for item in active {
        if let Some(eid) = item.id.strip_prefix("entry:") {
            attn_map.insert(eid.to_string(), item.score);
        }
    }
    let enriched: Vec<Value> = entries
        .into_iter()
        .map(|e| {
            let mut v = serde_json::to_value(&e).unwrap();
            if let Some(obj) = v.as_object_mut() {
                obj.insert("attention_score".into(), json!(attn_map.get(&e.id).copied().unwrap_or(0.0)));
                if let Some(t) = traces.get(&e.id) {
                    obj.insert("sensory_load".into(), json!(t.sensory_load));
                    obj.insert("adhd_salience".into(), json!(t.adhd_salience));
                    obj.insert("calm_mode_recommended".into(), json!(t.calm_mode_recommended));
                }
            }
            v
        })
        .collect();
    Ok(Json(json!({ "entries": enriched, "edges": edges, "profile": profile })))
}

async fn handle_entry(
    State(st): State<Arc<BridgeState>>,
    AxumPath(id): AxumPath<String>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    match st.store.get_entry(&id, true) {
        Ok(Some(ev)) => Ok(Json(serde_json::to_value(ev).unwrap())),
        Ok(None) => Err((StatusCode::NOT_FOUND, Json(json!({ "error": "entry not found" })))),
        Err(e) => Err((StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e })))),
    }
}

async fn handle_attention_now(State(st): State<Arc<BridgeState>>) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let items = st
        .store
        .with_conn(|c| crate::attention::top_active(c, crate::attention::DEFAULT_SPACE, 12, crate::attention::now_ms()))
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(json!({ "space": crate::attention::DEFAULT_SPACE, "items": items })))
}

#[derive(Debug, Deserialize)]
struct AttentionEventsReq {
    #[serde(default)]
    space: Option<String>,
    #[serde(default)]
    half_life_sec: Option<f64>,
    events: Vec<crate::attention::AttentionEvent>,
}

async fn handle_attention_events(
    State(st): State<Arc<BridgeState>>,
    Json(req): Json<AttentionEventsReq>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let space = req.space.unwrap_or_else(|| crate::attention::DEFAULT_SPACE.to_string());
    let hl = req.half_life_sec.unwrap_or(crate::attention::DEFAULT_HALF_LIFE_SEC);
    st.store
        .with_conn(|c| crate::attention::record_events(c, &space, &req.events, hl))
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(json!({ "ok": true, "recorded": req.events.len() })))
}

async fn handle_get_profile(State(st): State<Arc<BridgeState>>) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let prof = st
        .store
        .get_profile()
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(serde_json::to_value(prof).unwrap()))
}

async fn handle_set_profile(
    State(st): State<Arc<BridgeState>>,
    Json(prof): Json<crate::neuro_gate::CognitiveProfile>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    st.store
        .set_profile(&prof)
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(serde_json::to_value(prof).unwrap()))
}

async fn handle_get_trace(
    State(st): State<Arc<BridgeState>>,
    AxumPath(id): AxumPath<String>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    match st.store.get_cognitive_trace(&id) {
        Ok(Some(t)) => Ok(Json(serde_json::to_value(t).unwrap())),
        Ok(None) => Err((StatusCode::NOT_FOUND, Json(json!({ "error": "trace not found" })))),
        Err(e) => Err((StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e })))),
    }
}

async fn handle_verify(State(st): State<Arc<BridgeState>>) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let rep = st
        .store
        .verify_chain()
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(serde_json::to_value(rep).unwrap()))
}

#[derive(Debug, Deserialize)]
struct TranslateReq {
    input: String,
    target: String,
}

async fn handle_translate(Json(req): Json<TranslateReq>) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let res = translate_noether(&req.input, &req.target)
        .map_err(|e| (StatusCode::BAD_REQUEST, Json(json!({ "error": e }))))?;
    Ok(Json(serde_json::to_value(res).unwrap()))
}

#[derive(Debug, Deserialize)]
struct PrivacyReq {
    text: String,
    #[serde(default)]
    flagged_names: Vec<String>,
}

async fn handle_privacy_preview(Json(req): Json<PrivacyReq>) -> Json<Value> {
    Json(serde_json::to_value(scrub_pii(&req.text, &req.flagged_names)).unwrap())
}

#[derive(Debug, Deserialize)]
struct OtsReq {
    #[serde(default)]
    submit_remote: bool,
    #[serde(default)]
    query_btc_height: bool,
}

async fn handle_ots_stamp(
    State(st): State<Arc<BridgeState>>,
    Json(req): Json<OtsReq>,
) -> Result<Json<Value>, (StatusCode, Json<Value>)> {
    let res = stamp_vault_merkle_root(&st.store, req.submit_remote, None, req.query_btc_height)
        .await
        .map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, Json(json!({ "error": e }))))?;
    Ok(Json(serde_json::to_value(res).unwrap()))
}

#[derive(Debug, Serialize, Deserialize)]
struct ToggleReq {
    enabled: bool,
}

async fn handle_mcp_get_toggle(State(st): State<Arc<BridgeState>>) -> Json<Value> {
    Json(json!({ "enabled": st.mcp.is_enabled() }))
}

async fn handle_mcp_post_toggle(
    State(st): State<Arc<BridgeState>>,
    Json(req): Json<ToggleReq>,
) -> Json<Value> {
    st.mcp.set_enabled(req.enabled);
    Json(json!({ "enabled": st.mcp.is_enabled() }))
}

async fn handle_mcp_rpc(
    State(st): State<Arc<BridgeState>>,
    Json(req): Json<RpcRequest>,
) -> Json<Value> {
    Json(serde_json::to_value(st.mcp.handle_request(req)).unwrap())
}

async fn handle_mcp_sse(
    State(st): State<Arc<BridgeState>>,
) -> Sse<impl tokio_stream::Stream<Item = Result<SseEvent, Infallible>>> {
    let enabled = st.mcp.is_enabled();
    let stream = tokio_stream::once(Ok(SseEvent::default()
        .event("ready")
        .data(json!({ "server": "neurovault-mcp", "enabled": enabled }).to_string())));
    Sse::new(stream).keep_alive(KeepAlive::default())
}

pub fn build_router(state: Arc<BridgeState>) -> Router {
    let cors = CorsLayer::new()
        .allow_origin(Any)
        .allow_methods(Any)
        .allow_headers(Any);
    Router::new()
        .route("/api/capture", post(handle_capture))
        .route("/api/graph", get(handle_graph))
        .route("/api/entries/:id", get(handle_entry))
        .route("/api/attention/now", get(handle_attention_now))
        .route("/api/attention/events", post(handle_attention_events))
        .route("/api/cognitive/profile", get(handle_get_profile).post(handle_set_profile))
        .route("/api/cognitive/trace/:id", get(handle_get_trace))
        .route("/api/verify", post(handle_verify))
        .route("/api/translate", post(handle_translate))
        .route("/api/privacy/preview", post(handle_privacy_preview))
        .route("/api/ots/stamp", post(handle_ots_stamp))
        .route("/api/mcp/toggle", get(handle_mcp_get_toggle).post(handle_mcp_post_toggle))
        .route("/api/mcp/rpc", post(handle_mcp_rpc))
        .route("/api/mcp/sse", get(handle_mcp_sse))
        .layer(cors)
        .with_state(state)
}

/// Bind strictly to 127.0.0.1 (never exposed to LAN/internet).
pub async fn serve_localhost(state: Arc<BridgeState>, port: u16) -> Result<(), String> {
    let addr = SocketAddr::from(([127, 0, 0, 1], port));
    let app = build_router(state);
    let listener = tokio::net::TcpListener::bind(addr)
        .await
        .map_err(|e| format!("bind {}: {}", addr, e))?;
    axum::serve(listener, app)
        .await
        .map_err(|e| format!("serve bridge: {}", e))
}
