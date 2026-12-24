// NeuroVault MV3 background service worker — forwards opt-in captures strictly to 127.0.0.1.
chrome.runtime.onMessage.addListener((msg, _sender, sendResponse) => {
  if (msg?.type !== 'nv_capture') return false;

  chrome.storage.local.get(['enabled', 'port', 'token'], async (cfg) => {
    if (!cfg.enabled) {
      sendResponse({ ok: false, reason: 'capture disabled by user toggle' });
      return;
    }
    const port = Number(cfg.port) || 17890;
    const token = String(cfg.token || '').trim();
    if (!token) {
      sendResponse({ ok: false, reason: 'missing localhost bearer token' });
      return;
    }
    try {
      const resp = await fetch(`http://127.0.0.1:${port}/api/capture`, {
        method: 'POST',
        headers: {
          'Content-Type': 'application/json',
          Authorization: `Bearer ${token}`,
        },
        body: JSON.stringify(msg.payload),
      });
      sendResponse({ ok: resp.ok, status: resp.status });
    } catch (err) {
      sendResponse({ ok: false, reason: String(err) });
    }
  });
  return true; // keep channel open for async sendResponse
});
