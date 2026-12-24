import type { BrainPoint } from './decoder';

export interface MemoryNode {
  id: string;
  title: string;
  content: string;
  speakerRole: 'human' | 'assistant' | 'third_party';
  source: string;
  lobeId: number;
  structureId: number;
  timestampUtc: string;
  tags: string[];
  parentIdx: number;
  x: number;
  y: number;
  z: number;
  birth: number;
  lock: number;
  era: number;
  attentionScore?: number;
  sensoryLoad?: number;
  adhdSalience?: number;
}

export interface GraphEdge {
  src: number;
  dst: number;
  kind: 'parent' | 'cross' | 'cite';
}

export interface BrainGraph {
  nodes: MemoryNode[];
  edges: GraphEdge[];
  adjacency: number[][];
}

/** Deterministic Mulberry32 PRNG so graph layouts are 100% reproducible. */
export function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * Deterministic seeded graph builder:
 *  - Maps nodes onto anatomical brain points matching their lobe_id.
 *  - Connects each node to a nearby parent in the same lobe (forming a spine/tree).
 *  - Adds ~52% secondary cross-link semantic/citation edges for thought hops.
 */
export function buildGraph(
  rawNodes: Array<Omit<MemoryNode, 'parentIdx' | 'x' | 'y' | 'z' | 'birth' | 'lock' | 'era' | 'structureId'>>,
  atlas: BrainPoint[],
  seed = 1337,
  explicitLinks: Array<[string, string]> = [],
): BrainGraph {
  const rng = mulberry32(seed);
  const byLobe: BrainPoint[][] = Array.from({ length: 8 }, () => []);
  for (const pt of atlas) {
    byLobe[Math.min(7, Math.max(0, pt.lobeId))].push(pt);
  }

  // Sort chronologically so timeline scrubber grows organically from earliest (brainstem) outward.
  const ordered = [...rawNodes].sort((a, b) => a.timestampUtc.localeCompare(b.timestampUtc));
  const idToIdx = new Map<string, number>();

  const nodes: MemoryNode[] = ordered.map((item, idx) => {
    idToIdx.set(item.id, idx);
    const pool = byLobe[item.lobeId]?.length ? byLobe[item.lobeId] : atlas;
    const pt = pool[Math.floor(rng() * pool.length)] ?? { x: 0, y: 0, z: 0, lobeId: item.lobeId, structureId: 0 };
    const tNorm = ordered.length <= 1 ? 0.5 : idx / (ordered.length - 1);
    const birth = Math.min(0.95, tNorm * 0.8 + (item.lobeId === 7 ? 0 : 0.05));
    return {
      ...item,
      structureId: pt.structureId,
      parentIdx: -1,
      x: pt.x,
      y: pt.y,
      z: pt.z,
      birth,
      lock: Math.min(1, birth + 0.14 + rng() * 0.06),
      era: tNorm,
    };
  });

  const edges: GraphEdge[] = [];
  const adjacency: number[][] = Array.from({ length: nodes.length }, () => []);
  const edgeSet = new Set<string>();

  const pushEdge = (src: number, dst: number, kind: GraphEdge['kind']) => {
    if (src === dst || src < 0 || dst < 0 || src >= nodes.length || dst >= nodes.length) return;
    const key = src < dst ? `${src}:${dst}` : `${dst}:${src}`;
    if (edgeSet.has(key)) return;
    edgeSet.add(key);
    edges.push({ src, dst, kind });
    adjacency[src].push(dst);
    adjacency[dst].push(src);
  };

  // 1. Connect each node to a nearby earlier parent inside the same lobe (or nearest prior node).
  const lobeMembers: number[][] = Array.from({ length: 8 }, () => []);
  for (let i = 0; i < nodes.length; i++) {
    const n = nodes[i];
    const pool = lobeMembers[n.lobeId];
    if (pool.length > 0) {
      let best = pool[0];
      let bestD = Infinity;
      const sampleCount = Math.min(pool.length, 18);
      for (let s = 0; s < sampleCount; s++) {
        const cand = pool[pool.length - 1 - Math.floor((s * pool.length) / sampleCount)];
        const c = nodes[cand];
        const dx = n.x - c.x;
        const dy = n.y - c.y;
        const dz = n.z - c.z;
        const d2 = dx * dx + dy * dy + dz * dz;
        if (d2 < bestD) {
          bestD = d2;
          best = cand;
        }
      }
      n.parentIdx = best;
      pushEdge(best, i, 'parent');
    } else if (i > 0) {
      // Anchor new lobe root to nearest earlier node (often brainstem genesis).
      n.parentIdx = 0;
      pushEdge(0, i, 'parent');
    }
    pool.push(i);
  }

  // 2. Explicit citation edges from vault.
  for (const [srcId, dstId] of explicitLinks) {
    const s = idToIdx.get(srcId);
    const d = idToIdx.get(dstId);
    if (s !== undefined && d !== undefined) {
      pushEdge(s, d, 'cite');
    }
  }

  // 3. Add ~52% secondary cross-links based on shared tags / proximity for rich thought hops.
  const targetCross = Math.round(nodes.length * 0.52);
  let added = 0;
  for (let attempt = 0; attempt < targetCross * 4 && added < targetCross && nodes.length > 2; attempt++) {
    const a = Math.floor(rng() * nodes.length);
    const b = Math.floor(rng() * nodes.length);
    if (a === b) continue;
    const key = a < b ? `${a}:${b}` : `${b}:${a}`;
    if (edgeSet.has(key)) continue;
    pushEdge(a, b, 'cross');
    added++;
  }

  return { nodes, edges, adjacency };
}
