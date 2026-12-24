use neurovault_core::bridge::{load_or_create_token, serve_localhost, BridgeState};
use neurovault_core::capture::{CaptureConfig, WatcherManager};
use neurovault_core::ledger::VaultStore;
use neurovault_core::mcp::McpServer;
use std::path::PathBuf;
use std::sync::Arc;

#[tokio::main]
async fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vault_dir = args
        .iter()
        .position(|a| a == "--vault")
        .and_then(|i| args.get(i + 1))
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("./neurovault_data"));

    let port: u16 = args
        .iter()
        .position(|a| a == "--port")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(17890);

    let stdio_mcp = args.iter().any(|a| a == "--mcp-stdio");
    let mcp_on = args.iter().any(|a| a == "--enable-mcp") || stdio_mcp;

    let store = VaultStore::open(&vault_dir).expect("failed to open NeuroVault");
    let mcp = McpServer::new(store.clone(), mcp_on);

    if stdio_mcp {
        if let Err(e) = mcp.serve_stdio() {
            eprintln!("neurovault mcp stdio error: {}", e);
            std::process::exit(1);
        }
        return;
    }

    let token = load_or_create_token(&store).expect("failed to initialize bridge token");
    let _watchers = WatcherManager::start(store.clone(), &CaptureConfig::default())
        .expect("failed to start watcher manager");

    eprintln!(
        "NeuroVault daemon listening on http://127.0.0.1:{} (vault={}, mcp_enabled={}, token_file={}/bridge.token)",
        port,
        vault_dir.display(),
        mcp.is_enabled(),
        store.data_dir().display()
    );
    let _ = token;
    let state = Arc::new(BridgeState { store, mcp, bearer_token: token });
    if let Err(e) = serve_localhost(state, port).await {
        eprintln!("bridge error: {}", e);
        std::process::exit(1);
    }
}
