// Clean-room DOM observer for ChatGPT, Claude, Gemini, and Grok.
// Strictly inactive unless the user explicitly enables capture in the extension popup.
(() => {
  const seen = new Set();

  function detectSource() {
    const h = location.hostname;
    if (h.includes('chatgpt') || h.includes('openai')) return 'chatgpt';
    if (h.includes('claude')) return 'claude';
    if (h.includes('gemini')) return 'gemini';
    if (h.includes('grok')) return 'grok';
    return 'browser';
  }

  function extractTurns() {
    const nodes = document.querySelectorAll('[data-message-author-role], article');
    const source = detectSource();
    const out = [];
    for (const el of nodes) {
      const roleAttr = el.getAttribute('data-message-author-role') || '';
      const text = (el.textContent || '').trim();
      if (!text || text.length < 2) continue;
      const key = `${source}:${roleAttr}:${text.slice(0, 80)}:${text.length}`;
      if (seen.has(key)) continue;
      seen.add(key);

      let speakerRole = 'third_party';
      if (roleAttr === 'user' || roleAttr === 'human') speakerRole = 'human';
      else if (roleAttr === 'assistant' || roleAttr === 'model') speakerRole = 'assistant';

      out.push({
        speaker_role: speakerRole,
        source,
        title: document.title || `${source} chat`,
        content: text.slice(0, 12000),
        tags: ['browser', source],
      });
    }
    return out;
  }

  function scanIfEnabled() {
    chrome.storage.local.get(['enabled'], (cfg) => {
      if (!cfg.enabled) return;
      for (const payload of extractTurns()) {
        chrome.runtime.sendMessage({ type: 'nv_capture', payload });
      }
    });
  }

  const obs = new MutationObserver(() => {
    window.clearTimeout(window.__nvScanTimer);
    window.__nvScanTimer = window.setTimeout(scanIfEnabled, 1200);
  });
  obs.observe(document.body, { childList: true, subtree: true });
})();
