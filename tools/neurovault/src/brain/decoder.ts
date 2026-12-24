export interface BrainPoint {
  x: number;
  y: number;
  z: number;
  lobeId: number;
  structureId: number;
}

export const LOBE_NAMES = [
  'Prefrontal',
  'Frontal',
  'Parietal',
  'Occipital',
  'Temporal',
  'Limbic',
  'Cerebellum',
  'Brainstem',
] as const;

export const LOBE_NOETHER_ROLES = [
  'Infinite Lean 4 Theorems & Conjectures',
  'Combinatorics (Ramsey, van der Waerden, Rado)',
  'Algebra & Autonomous Q-SOS Synthesis',
  'Visual Graph & Noether-Core Translation',
  'Living Files, Notes & Conversations',
  'Failure Memory & Counterexample Refutations',
  'Frozen TCB Verification (DRAT / Kernel)',
  'SHA-256 Ledger Genesis & OpenTimestamps',
] as const;

export const LOBE_COLORS: string[] = [
  '#6366f1', // Prefrontal - indigo
  '#38bdf8', // Frontal - sky
  '#10b981', // Parietal - emerald
  '#f59e0b', // Occipital - amber
  '#a855f7', // Temporal - purple
  '#f43f5e', // Limbic - rose
  '#2dd4bf', // Cerebellum - teal
  '#94a3b8', // Brainstem - slate
];

export const SPEAKER_COLORS: Record<string, string> = {
  human: '#38bdf8',
  assistant: '#a855f7',
  third_party: '#f59e0b',
};

export const SOURCE_COLORS: Record<string, string> = {
  'noether-ledger': '#6366f1',
  'noether-core': '#f59e0b',
  obsidian: '#a855f7',
  claude: '#ec4899',
  chatgpt: '#10b981',
  gemini: '#38bdf8',
  grok: '#f97316',
  git: '#94a3b8',
  note: '#22d3ee',
};

/**
 * Decode NeuroVault's compact 8-byte binary point cloud:
 *   int16 x, y, z  (little-endian, normalized by / 32767)
 *   uint8 lobe_id  (0..7)
 *   uint8 struct_id (0..23)
 */
export function decodeBrainBinary(buffer: ArrayBuffer | Uint8Array): BrainPoint[] {
  const bytes = buffer instanceof Uint8Array ? buffer : new Uint8Array(buffer);
  if (bytes.byteLength % 8 !== 0) {
    throw new Error(`Invalid brain binary length ${bytes.byteLength}: expected multiple of 8`);
  }
  const count = bytes.byteLength / 8;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const out: BrainPoint[] = new Array(count);

  for (let i = 0; i < count; i++) {
    const off = i * 8;
    out[i] = {
      x: view.getInt16(off, true) / 32767,
      y: view.getInt16(off + 2, true) / 32767,
      z: view.getInt16(off + 4, true) / 32767,
      lobeId: view.getUint8(off + 6),
      structureId: view.getUint8(off + 7),
    };
  }
  return out;
}
