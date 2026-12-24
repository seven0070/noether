const enabledEl = document.getElementById('enabled');
const portEl = document.getElementById('port');
const tokenEl = document.getElementById('token');
const statusEl = document.getElementById('status');

chrome.storage.local.get(['enabled', 'port', 'token'], (cfg) => {
  enabledEl.checked = Boolean(cfg.enabled);
  portEl.value = cfg.port || 17890;
  tokenEl.value = cfg.token || '';
});

document.getElementById('save').addEventListener('click', () => {
  chrome.storage.local.set(
    {
      enabled: enabledEl.checked,
      port: Number(portEl.value) || 17890,
      token: tokenEl.value.trim(),
    },
    () => {
      statusEl.textContent = enabledEl.checked ? 'Capture enabled (localhost only).' : 'Capture disabled.';
    },
  );
});
