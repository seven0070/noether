use crate::ledger::{NewEntry, SearchQuery, SpeakerRole, VaultStore};
use crate::living::{list_living_files, read_living_file};
use crate::noether_bridge::translate_noether;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

#[derive(Clone)]
pub struct McpServer {
    pub store: VaultStore,
    pub enabled: Arc<AtomicBool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RpcRequest {
    pub jsonrpc: Option<String>,
    pub id: Option<Value>,
    pub method: String,
    pub params: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RpcResponse {
    pub jsonrpc: String,
    pub id: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<Value>,
}

impl McpServer {
    pub fn new(store: VaultStore, initially_enabled: bool) -> Self {
        Self {
            store,
            enabled: Arc::new(AtomicBool::new(initially_enabled)),
        }
    }

    pub fn set_enabled(&self, on: bool) {
        self.enabled.store(on, Ordering::SeqCst);
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled.load(Ordering::SeqCst)
    }

    pub fn tools_list() -> Value {
        json!({
            "tools": [
                {
                    "name": "search_memory",
                    "description": "Full-text search across NeuroVault's hash-chained local memory with strict speaker separation.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["query"],
                        "properties": {
                            "query": {"type": "string"},
                            "speaker_role": {"type": "string", "enum": ["human", "assistant", "third_party"]},
                            "source": {"type": "string"},
                            "date_from": {"type": "string"},
                            "date_to": {"type": "string"},
                            "limit": {"type": "integer", "minimum": 1, "maximum": 200}
                        }
                    }
                },
                {
                    "name": "get_entry",
                    "description": "Fetch an immutable entry by UUIDv7, optionally including its version history.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["id"],
                        "properties": {
                            "id": {"type": "string"},
                            "include_versions": {"type": "boolean"}
                        }
                    }
                },
                {
                    "name": "get_neighbors",
                    "description": "Traverse graph citation and version neighbors up to depth hops.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["entry_id"],
                        "properties": {
                            "entry_id": {"type": "string"},
                            "depth": {"type": "integer", "minimum": 1, "maximum": 4}
                        }
                    }
                },
                {
                    "name": "add_memory_note",
                    "description": "Append a new assistant-attributed memory note into the hash-chained ledger.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["title", "content"],
                        "properties": {
                            "title": {"type": "string"},
                            "content": {"type": "string"},
                            "tags": {"type": "array", "items": {"type": "string"}},
                            "assistant_id": {"type": "string"}
                        }
                    }
                },
                {
                    "name": "list_living_files",
                    "description": "List generated plain-Markdown Living File summaries in the vault.",
                    "inputSchema": {"type": "object", "properties": {}}
                },
                {
                    "name": "read_living_file",
                    "description": "Safely read a Living File Markdown summary by relative path.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["path"],
                        "properties": {
                            "path": {"type": "string"}
                        }
                    }
                },
                {
                    "name": "translate_noether",
                    "description": "Translate Noether-Core (.ncore) or memory notes into english, latex, lean4, or ncore.",
                    "inputSchema": {
                        "type": "object",
                        "required": ["input", "target"],
                        "properties": {
                            "input": {"type": "string"},
                            "target": {"type": "string", "enum": ["english", "latex", "lean4", "ncore"]}
                        }
                    }
                },
                {
                    "name": "focus_now",
                    "description": "Ask Caudal temporal attention memory what matters right now (globally or within a topic).",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "space": {"type": "string"},
                            "topic": {"type": "string"},
                            "k": {"type": "integer", "minimum": 1, "maximum": 50}
                        }
                    }
                },
                {
                    "name": "get_cognitive_gate",
                    "description": "Inspect the active AuDHD (ADHD + Autism) + HSP cognitive gate profile and optionally an entry's trace.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "entry_id": {"type": "string"}
                        }
                    }
                }
            ]
        })
    }

    pub fn handle_request(&self, req: RpcRequest) -> RpcResponse {
        let id = req.id.clone().unwrap_or(Value::Null);
        if !self.is_enabled() && req.method != "initialize" {
            return err_resp(id, -32001, "MCP memory server is disabled by master switch");
        }
        match req.method.as_str() {
            "initialize" => ok_resp(
                id,
                json!({
                    "protocolVersion": "2025-03-26",
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "neurovault-mcp", "version": "0.1.0"}
                }),
            ),
            "tools/list" => ok_resp(id, Self::tools_list()),
            "tools/call" => {
                let params = req.params.unwrap_or_else(|| json!({}));
                let name = params.get("name").and_then(|x| x.as_str()).unwrap_or("");
                let args = params.get("arguments").cloned().unwrap_or_else(|| json!({}));
                match self.dispatch_tool(name, args) {
                    Ok(val) => ok_resp(
                        id,
                        json!({
                            "content": [{"type": "text", "text": serde_json::to_string_pretty(&val).unwrap_or_default()}],
                            "structuredContent": val
                        }),
                    ),
                    Err(msg) => err_resp(id, -32602, &msg),
                }
            }
            other => err_resp(id, -32601, &format!("method {:?} not found", other)),
        }
    }

    fn dispatch_tool(&self, name: &str, args: Value) -> Result<Value, String> {
        match name {
            "search_memory" => {
                let query = args
                    .get("query")
                    .and_then(|x| x.as_str())
                    .ok_or("search_memory requires string 'query'")?
                    .to_string();
                let speaker_role = match args.get("speaker_role").and_then(|x| x.as_str()) {
                    Some(r) => Some(SpeakerRole::parse(r)?),
                    None => None,
                };
                let hits = self.store.search_fts(&SearchQuery {
                    query,
                    speaker_role,
                    source: args.get("source").and_then(|x| x.as_str()).map(String::from),
                    date_from: args.get("date_from").and_then(|x| x.as_str()).map(String::from),
                    date_to: args.get("date_to").and_then(|x| x.as_str()).map(String::from),
                    limit: args.get("limit").and_then(|x| x.as_u64()).map(|n| n as usize),
                })?;
                // Pass every recalled result through Caudal + AuDHD/HSP egress regulation!
                let regulated = self
                    .store
                    .with_conn(|c| crate::neuro_gate::process_egress(c, hits, crate::attention::now_ms()))?;
                Ok(json!({
                    "count": regulated.items.len(),
                    "entries": regulated.items,
                    "attention_scores": regulated.attention_scores,
                    "sensory_load": regulated.sensory_load,
                    "calm_mode_active": regulated.calm_mode_active,
                    "thread_recovery_hint": regulated.thread_recovery_hint,
                    "deferred_count": regulated.deferred_count
                }))
            }
            "get_entry" => {
                let id = args
                    .get("id")
                    .and_then(|x| x.as_str())
                    .ok_or("get_entry requires string 'id'")?;
                let include_versions = args
                    .get("include_versions")
                    .and_then(|x| x.as_bool())
                    .unwrap_or(false);
                match self.store.get_entry(id, include_versions)? {
                    Some(ev) => Ok(serde_json::to_value(ev).unwrap()),
                    None => Err(format!("entry {:?} not found", id)),
                }
            }
            "get_neighbors" => {
                let id = args
                    .get("entry_id")
                    .and_then(|x| x.as_str())
                    .ok_or("get_neighbors requires string 'entry_id'")?;
                let depth = args.get("depth").and_then(|x| x.as_u64()).unwrap_or(1) as usize;
                let ns = self.store.get_neighbors(id, depth)?;
                Ok(json!({ "entry_id": id, "depth": depth, "neighbors": ns }))
            }
            "add_memory_note" => {
                let title = args
                    .get("title")
                    .and_then(|x| x.as_str())
                    .ok_or("add_memory_note requires string 'title'")?
                    .to_string();
                let content = args
                    .get("content")
                    .and_then(|x| x.as_str())
                    .ok_or("add_memory_note requires string 'content'")?
                    .to_string();
                let mut tags: Vec<String> = args
                    .get("tags")
                    .and_then(|x| x.as_array())
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|v| v.as_str().map(String::from))
                            .collect()
                    })
                    .unwrap_or_default();
                let assistant_id = args
                    .get("assistant_id")
                    .and_then(|x| x.as_str())
                    .unwrap_or("mcp-assistant");
                tags.push(format!("assistant:{}", assistant_id));
                // Strictly force speaker_role = Assistant so AI notes never masquerade as human words!
                let entry = self.store.append_entry(NewEntry {
                    speaker_role: SpeakerRole::Assistant,
                    source: format!("mcp:{}", assistant_id),
                    title,
                    content,
                    parent_version_id: None,
                    tags,
                    lobe_id: None,
                    timestamp_utc: None,
                })?;
                Ok(serde_json::to_value(entry).unwrap())
            }
            "list_living_files" => {
                let files = list_living_files(&self.store)?;
                Ok(json!({ "files": files }))
            }
            "read_living_file" => {
                let path = args
                    .get("path")
                    .and_then(|x| x.as_str())
                    .ok_or("read_living_file requires string 'path'")?;
                let content = read_living_file(&self.store, path)?;
                Ok(json!({ "path": path, "content": content }))
            }
            "translate_noether" => {
                let input = args
                    .get("input")
                    .and_then(|x| x.as_str())
                    .ok_or("translate_noether requires string 'input'")?;
                let target = args
                    .get("target")
                    .and_then(|x| x.as_str())
                    .ok_or("translate_noether requires string 'target'")?;
                let res = translate_noether(input, target)?;
                Ok(serde_json::to_value(res).unwrap())
            }
            "focus_now" => {
                let space = args
                    .get("space")
                    .and_then(|x| x.as_str())
                    .unwrap_or(crate::attention::DEFAULT_SPACE);
                let k = args.get("k").and_then(|x| x.as_u64()).unwrap_or(8) as usize;
                let now = crate::attention::now_ms();
                let items = if let Some(topic) = args.get("topic").and_then(|x| x.as_str()) {
                    let tkey = if topic.starts_with("topic:") { topic.to_string() } else { format!("topic:{}", topic.to_ascii_lowercase()) };
                    self.store.with_conn(|c| crate::attention::recall(c, space, "speaker:human", &[tkey], k, now))?
                } else {
                    self.store.with_conn(|c| crate::attention::top_active(c, space, k, now))?
                };
                Ok(json!({ "space": space, "items": items }))
            }
            "get_cognitive_gate" => {
                let profile = self.store.get_profile()?;
                let trace = if let Some(eid) = args.get("entry_id").and_then(|x| x.as_str()) {
                    self.store.get_cognitive_trace(eid)?
                } else {
                    None
                };
                Ok(json!({ "profile": profile, "trace": trace }))
            }
            other => Err(format!("unknown MCP tool {:?}", other)),
        }
    }

    /// Run JSON-RPC 2.0 MCP loop over stdin/stdout (used by Claude Code, Claude Desktop, Cursor, etc.).
    pub fn serve_stdio(&self) -> Result<(), String> {
        let stdin = std::io::stdin();
        let mut stdout = std::io::stdout();
        for line in stdin.lock().lines() {
            let line = line.map_err(|e| format!("stdio read: {}", e))?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let resp = match serde_json::from_str::<RpcRequest>(trimmed) {
                Ok(req) => self.handle_request(req),
                Err(e) => err_resp(Value::Null, -32700, &format!("parse error: {}", e)),
            };
            let out = serde_json::to_string(&resp).map_err(|e| e.to_string())?;
            writeln!(stdout, "{}", out).map_err(|e| format!("stdio write: {}", e))?;
            stdout.flush().map_err(|e| format!("stdio flush: {}", e))?;
        }
        Ok(())
    }
}

fn ok_resp(id: Value, result: Value) -> RpcResponse {
    RpcResponse {
        jsonrpc: "2.0".into(),
        id,
        result: Some(result),
        error: None,
    }
}

fn err_resp(id: Value, code: i64, message: &str) -> RpcResponse {
    RpcResponse {
        jsonrpc: "2.0".into(),
        id,
        result: None,
        error: Some(json!({ "code": code, "message": message })),
    }
}
