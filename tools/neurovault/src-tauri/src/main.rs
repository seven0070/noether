#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

use neurovault_core::bridge::{load_or_create_token, serve_localhost, BridgeState};
use neurovault_core::ledger::VaultStore;
use neurovault_core::mcp::McpServer;
use std::path::PathBuf;
use std::sync::Arc;

fn main() {
    let vault_dir = std::env::var("NEUROVAULT_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from("./neurovault_data"));
    let store = VaultStore::open(&vault_dir).expect("open vault");
    let mcp = McpServer::new(store.clone(), false);
    let bearer_token = load_or_create_token(&store).expect("bridge token");
    let state = Arc::new(BridgeState {
        store,
        mcp,
        bearer_token,
    });

    tauri::async_runtime::spawn(async move {
        let _ = serve_localhost(state, 17890).await;
    });

    tauri::Builder::default()
        .run(tauri::generate_context!())
        .expect("error while running NeuroVault");
}
