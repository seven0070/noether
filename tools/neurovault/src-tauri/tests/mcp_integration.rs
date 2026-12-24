use neurovault_core::ledger::{NewEntry, SpeakerRole, VaultStore};
use neurovault_core::living::sync_living_files;
use neurovault_core::mcp::{McpServer, RpcRequest};
use serde_json::json;
use uuid::Uuid;

fn call(mcp: &McpServer, method: &str, params: Option<serde_json::Value>) -> neurovault_core::mcp::RpcResponse {
    mcp.handle_request(RpcRequest {
        jsonrpc: Some("2.0".into()),
        id: Some(json!(1)),
        method: method.into(),
        params,
    })
}

#[test]
fn mcp_end_to_end_all_tools_and_master_switch() {
    let dir = std::env::temp_dir().join(format!("nv_mcp_int_{}", Uuid::now_v7()));
    let store = VaultStore::open(&dir).unwrap();
    let human = store
        .append_entry(NewEntry {
            speaker_role: SpeakerRole::Human,
            source: "obsidian".into(),
            title: "Human Proof Idea".into(),
            content: "Check van der Waerden W(3;2) = 9 using Noether".into(),
            parent_version_id: None,
            tags: vec!["vdw".into()],
            lobe_id: None,
            timestamp_utc: None,
        })
        .unwrap();
    sync_living_files(&store).unwrap();

    // Master switch OFF rejects tool calls (initialize still succeeds).
    let mcp = McpServer::new(store.clone(), false);
    assert!(call(&mcp, "initialize", None).result.is_some());
    assert!(call(&mcp, "tools/list", None).error.is_some());

    // Turn master switch ON.
    mcp.set_enabled(true);
    let tools = call(&mcp, "tools/list", None).result.unwrap();
    assert_eq!(tools["tools"].as_array().unwrap().len(), 9);

    // 1. add_memory_note forces speaker_role = assistant with assistant identity.
    let added = call(
        &mcp,
        "tools/call",
        Some(json!({
            "name": "add_memory_note",
            "arguments": {
                "title": "AI Followup",
                "content": format!("Confirmed W(3;2) = 9 citing [[{}]]", human.id),
                "tags": ["vdw"],
                "assistant_id": "claude-code"
            }
        })),
    )
    .result
    .unwrap();
    let note_id = added["structuredContent"]["id"].as_str().unwrap().to_string();
    assert_eq!(added["structuredContent"]["speaker_role"].as_str(), Some("assistant"));
    assert_eq!(added["structuredContent"]["source"].as_str(), Some("mcp:claude-code"));

    // 2. search_memory preserves strict speaker separation.
    let human_res = call(
        &mcp,
        "tools/call",
        Some(json!({
            "name": "search_memory",
            "arguments": { "query": "Waerden", "speaker_role": "human" }
        })),
    )
    .result
    .unwrap();
    assert_eq!(human_res["structuredContent"]["count"].as_u64(), Some(1));

    // 3. get_entry
    let ge = call(
        &mcp,
        "tools/call",
        Some(json!({
            "name": "get_entry",
            "arguments": { "id": note_id, "include_versions": true }
        })),
    )
    .result
    .unwrap();
    assert_eq!(ge["structuredContent"]["entry"]["id"].as_str(), Some(note_id.as_str()));

    // 4. get_neighbors
    let nb = call(
        &mcp,
        "tools/call",
        Some(json!({
            "name": "get_neighbors",
            "arguments": { "entry_id": human.id, "depth": 1 }
        })),
    )
    .result
    .unwrap();
    assert_eq!(nb["structuredContent"]["neighbors"].as_array().unwrap().len(), 1);

    // 5. list_living_files & 6. read_living_file
    let lf = call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "list_living_files", "arguments": {} })),
    )
    .result
    .unwrap();
    let rel = lf["structuredContent"]["files"][0]["rel_path"].as_str().unwrap();
    let rf = call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "read_living_file", "arguments": { "path": rel } })),
    )
    .result
    .unwrap();
    assert!(rf["structuredContent"]["content"].as_str().unwrap().contains(&human.id));

    // 7. translate_noether
    let tx = call(
        &mcp,
        "tools/call",
        Some(json!({
            "name": "translate_noether",
            "arguments": { "input": "x >= 4", "target": "english" }
        })),
    )
    .result
    .unwrap();
    assert!(tx["structuredContent"]["output"].as_str().unwrap().contains("is at least"));

    // 8. focus_now (Caudal temporal attention)
    let fn_res = call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "focus_now", "arguments": { "k": 5 } })),
    )
    .result
    .unwrap();
    assert!(!fn_res["structuredContent"]["items"].as_array().unwrap().is_empty());

    // 9. get_cognitive_gate (AuDHD + HSP profile & persisted entry trace)
    let cg_res = call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "get_cognitive_gate", "arguments": { "entry_id": note_id } })),
    )
    .result
    .unwrap();
    assert!(cg_res["structuredContent"]["trace"]["adhd_salience"].as_f64().is_some());
    assert!(cg_res["structuredContent"]["trace"]["sensory_load"].as_f64().is_some());

    // Path traversal & missing required params must return RPC error.
    assert!(call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "read_living_file", "arguments": { "path": "../secret" } }))
    )
    .error
    .is_some());
    assert!(call(
        &mcp,
        "tools/call",
        Some(json!({ "name": "search_memory", "arguments": {} }))
    )
    .error
    .is_some());

    // Final ledger integrity check.
    assert!(store.verify_chain().unwrap().valid);
    let _ = std::fs::remove_dir_all(dir);
}
