import { decodeBrainBinary, LOBE_NAMES, LOBE_NOETHER_ROLES } from './brain/decoder';
import { buildGraph, type MemoryNode } from './brain/graph';
import { BrainRenderer } from './brain/BrainRenderer';
import type { ColorMode } from './brain/Fallback2DRenderer';
import brainUrl from './assets/brain_20k.bin?url';

const BRIDGE_BASE = 'http://127.0.0.1:17890';

function seedDemoMemories() {
  const seeds = [
    { id: 'n-gen', title: 'Ledger Genesis (SHA-256)', content: 'Genesis anchor for NeuroVault + Noether hash chain.', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 7, tags: ['genesis', 'ots'] },
    { id: 'n-tcb', title: 'Frozen TCB Verification', content: 'internal/drat + internal/kernel verify every claim independently.', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 6, tags: ['drat', 'tcb'] },
    { id: 'n-r33', title: 'R(3,3) = 6 [PROVED]', content: 'Graph Ramsey R(3,3) = 6 (tier0:builtin, drat-trim verified).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 1, tags: ['ramsey', 'proved'] },
    { id: 'n-r34', title: 'R(3,4) = 9 [PROVED]', content: 'Graph Ramsey R(3,4) = 9 (SAT@8 + UNSAT@9 DRAT verified).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 1, tags: ['ramsey', 'proved'] },
    { id: 'n-vdw', title: 'W(3;2) = 9 [PROVED]', content: 'van der Waerden W(3;2) = 9 (SAT@8 + UNSAT@9 DRAT verified).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 1, tags: ['vdw', 'proved'] },
    { id: 'n-sos1', title: 'quartic_auto >= 4 [PROVED]', content: 'claim quartic_auto : sos_synth { poly: x^4 - 4*x^3 + 6*x^2 - 4*x + 5, lower_bound: auto }', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 2, tags: ['sos', 'algebra'] },
    { id: 'n-sos2', title: 'bivariate_quartic >= 3 [PROVED]', content: 'x^4 + y^4 - 2*x^2*y^2 + x^2 - 2*x*y + y^2 + 3 >= 3 (2 exact squares).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 2, tags: ['sos', 'algebra'] },
    { id: 'n-ref', title: 'false_ineq [REFUTED]', content: 'x^2 - 6*x + 5 >= 0 refuted at x = 2 (p = -3 < 0).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 5, tags: ['refuted', 'counterexample'] },
    { id: 'n-inf1', title: 'WR_3(x+y+c=z) = 13c+22', content: 'forall c >= 1, WR_3(x + y + c = z) = 13*c + 22 (Lean 4.37.1, 0 sorry).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 0, tags: ['infinite_theorem', 'lean4'] },
    { id: 'n-inf2', title: 'WR_3(x+2y+2c=z) = 42c+58', content: 'forall c >= 0, WR_3(x + 2*y + 2*c = z) = 42*c + 58 (CPS LRAT Lean 4).', speakerRole: 'assistant' as const, source: 'noether-ledger', lobeId: 0, tags: ['infinite_theorem', 'lean4'] },
    { id: 'n-ncore', title: 'Noether-Core Language', content: 'discover_ramsey r33 { r: 3, s: 3, max_n: 10 }\nclaim q : sos_synth { poly: x^4 - 4*x^3 + 6*x^2 - 4*x + 5, lower_bound: auto }', speakerRole: 'human' as const, source: 'noether-core', lobeId: 3, tags: ['ncore', 'translate'] },
    { id: 'n-user', title: 'Human Vision Note', content: 'Give Noether a 3D anatomical brain with its own language and strict human/AI separation.', speakerRole: 'human' as const, source: 'obsidian', lobeId: 4, tags: ['vision', 'living'] },
  ];
  // Fill out to 240 nodes across all 8 lobes for a rich interactive demo when daemon is offline.
  const out = seeds.map((s, i) => ({
    ...s,
    timestampUtc: `2026-12-20T${String(i).padStart(2, '0')}:00:00Z`,
  }));
  for (let i = seeds.length; i < 240; i++) {
    const base = seeds[i % seeds.length];
    out.push({
      id: `mem-${i}`,
      title: `${base.title} #${i}`,
      content: `${base.content}\n(Linked memory shard ${i} in ${LOBE_NAMES[base.lobeId]} lobe.)`,
      speakerRole: i % 4 === 0 ? 'human' : 'assistant',
      source: i % 4 === 0 ? 'obsidian' : base.source,
      lobeId: base.lobeId,
      tags: [...base.tags],
      timestampUtc: `2026-12-${String(20 + (i % 5)).padStart(2, '0')}T${String(i % 24).padStart(2, '0')}:${String(i % 60).padStart(2, '0')}:00Z`,
    });
  }
  return out;
}

function localTranslate(text: string, target: string): string {
  switch (target) {
    case 'english':
      return text
        .replaceAll('>=', ' is at least ')
        .replaceAll('<=', ' is at most ')
        .replaceAll('forall', 'for every');
    case 'latex':
      return `% Noether-Core -> LaTeX\n${text.replaceAll('_', '\\_').replaceAll('>=', '\\ge ').replaceAll('forall', '\\forall ')}`;
    case 'lean4':
      return `/- Noether-Core -> Lean 4 -/\nnamespace NeuroVault\n-- ${text.replaceAll('\n', '\n-- ')}\nend NeuroVault`;
    default:
      return text;
  }
}

async function boot(): Promise<void> {
  const canvas = document.getElementById('brain-canvas') as HTMLCanvasElement;
  const statusEl = document.getElementById('status-line')!;
  const badgeEl = document.getElementById('renderer-badge')!;
  const countEl = document.getElementById('node-count')!;
  const insp = document.getElementById('inspector')!;
  const tip = document.getElementById('hover-tip')!;

  const resp = await fetch(brainUrl);
  const atlas = decodeBrainBinary(await resp.arrayBuffer());

  let rawNodes: Array<{
    id: string;
    title: string;
    content: string;
    speakerRole: 'human' | 'assistant' | 'third_party';
    source: string;
    lobeId: number;
    timestampUtc: string;
    tags: string[];
  }> = seedDemoMemories();
  let explicitLinks: Array<[string, string]> = [['n-gen', 'n-tcb'], ['n-tcb', 'n-r33'], ['n-r33', 'n-inf1'], ['n-ncore', 'n-sos1']];

  try {
    const gResp = await fetch(`${BRIDGE_BASE}/api/graph`);
    if (gResp.ok) {
      const data = (await gResp.json()) as {
        entries: Array<{ id: string; title: string; content: string; speaker_role: 'human' | 'assistant' | 'third_party'; source: string; lobe_id: number; timestamp_utc: string; tags: string[] }>;
        edges: Array<{ src_id: string; dst_id: string }>;
      };
      if (data.entries.length > 0) {
        rawNodes = data.entries.map((e) => ({
          id: e.id,
          title: e.title,
          content: e.content,
          speakerRole: e.speaker_role,
          source: e.source,
          lobeId: e.lobe_id,
          timestampUtc: e.timestamp_utc,
          tags: e.tags,
        }));
        explicitLinks = data.edges.map((e) => [e.src_id, e.dst_id]);
        statusEl.textContent = `Connected to local NeuroVault daemon (${rawNodes.length} verified entries)`;
      }
    }
  } catch {
    statusEl.textContent = `Preview mode (20k anatomical atlas loaded; start neurovault-daemon for live vault sync)`;
  }

  const graph = buildGraph(rawNodes, atlas, 2026, explicitLinks);
  countEl.textContent = `${graph.nodes.length} nodes • ${atlas.length.toLocaleString()} atlas pts`;

  let selectedNode: MemoryNode | null = null;
  let currentTarget = 'ncore';

  const updateTranslation = async () => {
    const txOut = document.getElementById('insp-translation')!;
    if (!selectedNode) return;
    try {
      const r = await fetch(`${BRIDGE_BASE}/api/translate`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ input: selectedNode.content, target: currentTarget }),
      });
      if (r.ok) {
        const d = (await r.json()) as { output: string };
        txOut.textContent = d.output;
        return;
      }
    } catch {
      // Offline deterministic preview fallback.
    }
    txOut.textContent = localTranslate(selectedNode.content, currentTarget);
  };

  const renderer = new BrainRenderer({
    canvas,
    atlas,
    graph,
    onSelect: (node) => {
      selectedNode = node;
      if (!node) {
        insp.classList.add('hidden');
        return;
      }
      document.getElementById('insp-lobe')!.textContent = `${LOBE_NAMES[node.lobeId]} — ${LOBE_NOETHER_ROLES[node.lobeId]}`;
      document.getElementById('insp-title')!.textContent = node.title;
      document.getElementById('insp-speaker')!.textContent = node.speakerRole;
      document.getElementById('insp-source')!.textContent = node.source;
      document.getElementById('insp-date')!.textContent = node.timestampUtc.slice(0, 10);
      document.getElementById('insp-content')!.textContent = node.content;
      insp.classList.remove('hidden');
      void updateTranslation();
    },
    onHover: (node) => {
      if (!node) {
        tip.classList.add('hidden');
        return;
      }
      tip.textContent = `${node.title} (${LOBE_NAMES[node.lobeId]})`;
      tip.classList.remove('hidden');
    },
  });

  window.addEventListener('pointermove', (ev) => {
    tip.style.left = `${ev.clientX + 14}px`;
    tip.style.top = `${ev.clientY + 14}px`;
  });

  badgeEl.textContent = renderer.usingWebGL ? 'WebGL 3D' : '2D Fallback';

  document.getElementById('color-mode')!.addEventListener('change', (e) => {
    renderer.setColorMode((e.target as HTMLSelectElement).value as ColorMode);
  });
  document.getElementById('timeline')!.addEventListener('input', (e) => {
    renderer.setTimeline(parseFloat((e.target as HTMLInputElement).value));
  });
  document.getElementById('hop-btn')!.addEventListener('click', () => renderer.triggerThoughtHop());
  document.getElementById('insp-close')!.addEventListener('click', () => insp.classList.add('hidden'));
  document.getElementById('theme-btn')!.addEventListener('click', () => {
    const html = document.documentElement;
    html.dataset.theme = html.dataset.theme === 'dark' ? 'light' : 'dark';
  });

  document.querySelectorAll('.tx-btn').forEach((btn) => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('.tx-btn').forEach((b) => b.classList.remove('active'));
      btn.classList.add('active');
      currentTarget = (btn as HTMLElement).dataset.target ?? 'ncore';
      void updateTranslation();
    });
  });

  let mcpOn = false;
  const mcpBtn = document.getElementById('mcp-toggle')!;
  mcpBtn.addEventListener('click', async () => {
    mcpOn = !mcpOn;
    mcpBtn.textContent = `MCP: ${mcpOn ? 'ON' : 'OFF'}`;
    try {
      await fetch(`${BRIDGE_BASE}/api/mcp/toggle`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ enabled: mcpOn }),
      });
    } catch {
      // Offline mode.
    }
  });

  document.getElementById('verify-btn')!.addEventListener('click', async () => {
    try {
      const r = await fetch(`${BRIDGE_BASE}/api/verify`, { method: 'POST' });
      const d = (await r.json()) as { valid: boolean; entries_checked: number };
      statusEl.textContent = `Hash chain ${d.valid ? 'VALID' : 'TAMPERED'} (${d.entries_checked} entries verified)`;
    } catch {
      statusEl.textContent = 'Start neurovault-daemon to run live SHA-256 chain verification.';
    }
  });

  // AuDHD + HSP Gate & Caudal Focus panel wiring.
  const gatePanel = document.getElementById('gate-panel')!;
  const caudalList = document.getElementById('caudal-list')!;
  const calmCheck = document.getElementById('w-calm') as HTMLInputElement;
  const traceEl = document.getElementById('insp-trace')!;

  const refreshCaudal = async () => {
    caudalList.innerHTML = '';
    let items: Array<{ id: string; score: number }> = [];
    try {
      const r = await fetch(`${BRIDGE_BASE}/api/attention/now`);
      if (r.ok) {
        const d = (await r.json()) as { items: Array<{ id: string; score: number }> };
        items = d.items;
      }
    } catch {
      // Offline preview scores from top demo nodes.
      items = graph.nodes.slice(0, 6).map((n, i) => ({ id: n.title, score: 2.4 - i * 0.28 }));
    }
    for (const it of items.slice(0, 6)) {
      const li = document.createElement('li');
      const name = document.createElement('span');
      name.textContent = it.id;
      const sc = document.createElement('span');
      sc.className = 'pill';
      sc.textContent = it.score.toFixed(2);
      li.appendChild(name);
      li.appendChild(sc);
      li.addEventListener('click', () => renderer.triggerThoughtHop());
      caudalList.appendChild(li);
    }
  };

  document.getElementById('gate-btn')!.addEventListener('click', () => {
    gatePanel.classList.toggle('hidden');
    if (!gatePanel.classList.contains('hidden')) void refreshCaudal();
  });
  document.getElementById('gate-close')!.addEventListener('click', () => gatePanel.classList.add('hidden'));
  calmCheck.addEventListener('change', () => renderer.setCalmMode(calmCheck.checked));
  document.getElementById('gate-save')!.addEventListener('click', async () => {
    const profile = {
      adhd_salience_weight: parseFloat((document.getElementById('w-adhd') as HTMLInputElement).value),
      autism_precision_weight: parseFloat((document.getElementById('w-autism') as HTMLInputElement).value),
      hsp_sensitivity_weight: parseFloat((document.getElementById('w-hsp') as HTMLInputElement).value),
      max_chunks: parseInt((document.getElementById('w-chunks') as HTMLInputElement).value, 10) || 4,
      sensory_load_cap: 0.7,
      calm_mode: calmCheck.checked,
      base_half_life_sec: 3600,
    };
    renderer.setCalmMode(profile.calm_mode);
    try {
      await fetch(`${BRIDGE_BASE}/api/cognitive/profile`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(profile),
      });
      statusEl.textContent = `Saved AuDHD + HSP profile (Calm Mode: ${profile.calm_mode ? 'ON' : 'OFF'}, max chunks: ${profile.max_chunks})`;
    } catch {
      statusEl.textContent = `Applied AuDHD + HSP profile locally (Calm Mode: ${profile.calm_mode ? 'ON' : 'OFF'})`;
    }
  });

  // Update trace card whenever a node is clicked.
  canvas.addEventListener('click', async () => {
    if (!selectedNode) return;
    try {
      const r = await fetch(`${BRIDGE_BASE}/api/cognitive/trace/${encodeURIComponent(selectedNode.id)}`);
      if (r.ok) {
        const t = (await r.json()) as {
          adhd_salience: number;
          working_memory_chunks: string[];
          context_switch: boolean;
          ambiguity_flags: string[];
          sensory_load: number;
          calm_mode_recommended: boolean;
          caudal_intensity: number;
        };
        traceEl.textContent =
          `AuDHD + HSP Gate Trace — ADHD salience: ${t.adhd_salience.toFixed(2)} | ` +
          `Caudal intensity: ${t.caudal_intensity.toFixed(2)} | ` +
          `HSP sensory load: ${t.sensory_load.toFixed(2)}${t.calm_mode_recommended ? ' (Calm Mode recommended)' : ''} | ` +
          `Context switch: ${t.context_switch ? 'YES' : 'no'} | ` +
          `Ambiguity flags: ${t.ambiguity_flags.length ? t.ambiguity_flags.join(', ') : 'none'}`;
        return;
      }
    } catch {
      // Offline preview trace summary.
    }
    traceEl.textContent =
      `AuDHD + HSP Gate (local preview) — ADHD chunks: ${selectedNode.tags.length} | ` +
      `Lobe: ${LOBE_NAMES[selectedNode.lobeId]} | Speaker: ${selectedNode.speakerRole} | ` +
      `Calm Mode: ${calmCheck.checked ? 'ON' : 'OFF'}`;
  });

  const creditsModal = document.getElementById('credits-modal')!;
  document.getElementById('credits-btn')!.addEventListener('click', () => creditsModal.classList.remove('hidden'));
  document.getElementById('credits-close')!.addEventListener('click', () => creditsModal.classList.add('hidden'));

  const privacyModal = document.getElementById('privacy-modal')!;
  document.getElementById('privacy-btn')!.addEventListener('click', () => privacyModal.classList.remove('hidden'));
  document.getElementById('privacy-close')!.addEventListener('click', () => privacyModal.classList.add('hidden'));
  document.getElementById('privacy-run')!.addEventListener('click', async () => {
    const text = (document.getElementById('privacy-input') as HTMLTextAreaElement).value;
    const out = document.getElementById('privacy-output')!;
    try {
      const r = await fetch(`${BRIDGE_BASE}/api/privacy/preview`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ text, flagged_names: ['Alice Smith'] }),
      });
      if (r.ok) {
        out.textContent = JSON.stringify(await r.json(), null, 2);
        return;
      }
    } catch {
      // Offline scrubber fallback.
    }
    const red = text
      .replace(/[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}/g, '[REDACTED_EMAIL]')
      .replace(/(\+?\d{1,3}[\s\-]?)?(\(?\d{3}\)?[\s\-])\d{3}[\s\-]\d{4}/g, '[REDACTED_PHONE]');
    out.textContent = `Redacted preview:\n${red}`;
  });
}

void boot();
