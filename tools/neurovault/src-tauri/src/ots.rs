use crate::ledger::{compute_merkle_root, secure_file, VaultStore};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::PathBuf;

/// Official OpenTimestamps magic header bytes ("\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94").
pub const OTS_HEADER: &[u8] = &[
    0x00, 0x4f, 0x70, 0x65, 0x6e, 0x54, 0x69, 0x6d, 0x65, 0x73, 0x74, 0x61, 0x6d, 0x70, 0x73,
    0x00, 0x00, 0x50, 0x72, 0x6f, 0x6f, 0x66, 0x00, 0xbf, 0x89, 0xe2, 0xe8, 0x84, 0xe8, 0x92,
    0x94,
];

pub const DEFAULT_OTS_CALENDAR: &str = "https://a.pool.opentimestamps.org/digest";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StampResult {
    pub merkle_root: String,
    pub digest_bytes_sent: usize, // Always strictly 32 bytes — ZERO note content ever leaves machine.
    pub ots_path: String,
    pub calendar_submitted: bool,
    pub bitcoin_block_height: Option<u64>,
}

/// Build an `.ots` binary envelope containing ONLY the 32-byte SHA-256 digest and calendar receipt bytes.
pub fn encode_ots_proof(digest32: &[u8; 32], calendar_receipt: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(OTS_HEADER.len() + 2 + 32 + calendar_receipt.len());
    out.extend_from_slice(OTS_HEADER);
    out.push(0x01); // version
    out.push(0x08); // SHA-256 op tag
    out.extend_from_slice(digest32);
    out.extend_from_slice(calendar_receipt);
    out
}

/// Verify an `.ots` proof's header and embedded 32-byte SHA-256 Merkle root locally.
pub fn verify_ots_proof(ots_bytes: &[u8], expected_merkle_root_hex: &str) -> Result<bool, String> {
    if ots_bytes.len() < OTS_HEADER.len() + 34 {
        return Err("ots proof too short".into());
    }
    if &ots_bytes[..OTS_HEADER.len()] != OTS_HEADER {
        return Err("invalid OpenTimestamps header".into());
    }
    let off = OTS_HEADER.len();
    if ots_bytes[off] != 0x01 || ots_bytes[off + 1] != 0x08 {
        return Err("unsupported OTS version or hash opcode".into());
    }
    let got_hex = hex::encode(&ots_bytes[off + 2..off + 34]);
    Ok(got_hex.eq_ignore_ascii_case(expected_merkle_root_hex))
}

/// Compute the 32-byte Merkle root over the vault ledger, optionally submit ONLY that 32-byte hash
/// to an OpenTimestamps calendar server, and save `<vault>/ots/<root12>.ots` locally.
pub async fn stamp_vault_merkle_root(
    store: &VaultStore,
    submit_remote: bool,
    calendar_url: Option<&str>,
    query_btc_height: bool,
) -> Result<StampResult, String> {
    let entries = store.list_all_entries()?;
    let hashes: Vec<String> = entries.into_iter().map(|e| e.entry_hash).collect();
    let root_hex = compute_merkle_root(&hashes);
    let root_vec = hex::decode(&root_hex).map_err(|e| format!("decode merkle root: {}", e))?;
    if root_vec.len() != 32 {
        return Err("merkle root is not 32 bytes".into());
    }
    let mut digest32 = [0u8; 32];
    digest32.copy_from_slice(&root_vec);

    let mut calendar_receipt = Vec::new();
    let mut submitted = false;
    if submit_remote {
        let url = calendar_url.unwrap_or(DEFAULT_OTS_CALENDAR);
        let client = reqwest::Client::new();
        let resp = client
            .post(url)
            .header("Content-Type", "application/x-www-form-urlencoded")
            .body(digest32.to_vec()) // strictly 32 bytes!
            .send()
            .await
            .map_err(|e| format!("ots calendar post: {}", e))?;
        if resp.status().is_success() {
            calendar_receipt = resp.bytes().await.map_err(|e| e.to_string())?.to_vec();
            submitted = true;
        }
    }

    let ots_bytes = encode_ots_proof(&digest32, &calendar_receipt);
    let ots_path: PathBuf = store.vault_dir().join("ots").join(format!("{}.ots", &root_hex[..12]));
    fs::write(&ots_path, ots_bytes).map_err(|e| format!("write ots proof: {}", e))?;
    let _ = secure_file(&ots_path);

    let bitcoin_block_height = if query_btc_height {
        let client = reqwest::Client::new();
        match client.get("https://blockstream.info/api/blocks/tip/height").send().await {
            Ok(r) if r.status().is_success() => r.text().await.ok().and_then(|s| s.trim().parse::<u64>().ok()),
            _ => None,
        }
    } else {
        None
    };

    Ok(StampResult {
        merkle_root: root_hex,
        digest_bytes_sent: 32,
        ots_path: ots_path.to_string_lossy().to_string(),
        calendar_submitted: submitted,
        bitcoin_block_height,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ledger::{NewEntry, SpeakerRole};
    use uuid::Uuid;

    #[test]
    fn ots_roundtrip_embeds_only_32_byte_merkle_root() {
        let dir = std::env::temp_dir().join(format!("nv_ots_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();
        let e = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Human,
                source: "note".into(),
                title: "Secret Note".into(),
                content: "SUPER_PRIVATE_CONTENT_NEVER_SENT".into(),
                parent_version_id: None,
                tags: vec!["ots".into()],
                lobe_id: None,
                timestamp_utc: None,
            })
            .unwrap();
        let root_hex = compute_merkle_root(&[e.entry_hash]);
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&hex::decode(&root_hex).unwrap());

        let proof = encode_ots_proof(&digest, b"local-test-receipt");
        assert!(verify_ots_proof(&proof, &root_hex).unwrap());
        assert!(!verify_ots_proof(&proof, "0000000000000000000000000000000000000000000000000000000000000000").unwrap());
        assert!(!String::from_utf8_lossy(&proof).contains("SUPER_PRIVATE_CONTENT"));

        let _ = fs::remove_dir_all(dir);
    }
}
