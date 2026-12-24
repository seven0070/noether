import { describe, expect, it } from 'vitest';
import fs from 'node:fs';
import path from 'node:path';
import { decodeBrainBinary } from '../decoder';
import { buildGraph } from '../graph';
import { bfsShortestPath } from '../bfs';

describe('NeuroVault 3D Brain Visualizer', () => {
  it('decodes the 160,000-byte 20k-point binary anatomical asset across all 8 lobes', () => {
    const binPath = path.resolve(__dirname, '../../assets/brain_20k.bin');
    const raw = fs.readFileSync(binPath);
    expect(raw.byteLength).toBe(160_000);

    const pts = decodeBrainBinary(raw);
    expect(pts.length).toBe(20_000);

    const lobes = new Set<number>();
    for (const p of pts) {
      expect(p.x).toBeGreaterThanOrEqual(-1);
      expect(p.x).toBeLessThanOrEqual(1);
      expect(p.y).toBeGreaterThanOrEqual(-1);
      expect(p.y).toBeLessThanOrEqual(1);
      expect(p.z).toBeGreaterThanOrEqual(-1);
      expect(p.z).toBeLessThanOrEqual(1);
      expect(p.lobeId).toBeGreaterThanOrEqual(0);
      expect(p.lobeId).toBeLessThanOrEqual(7);
      lobes.add(p.lobeId);
    }
    expect(lobes.size).toBe(8);
  });

  it('builds deterministic seeded graph with parent spine and ~52% cross-links', () => {
    const binPath = path.resolve(__dirname, '../../assets/brain_20k.bin');
    const atlas = decodeBrainBinary(fs.readFileSync(binPath));
    const sample = Array.from({ length: 120 }, (_, i) => ({
      id: `entry-${i}`,
      title: `Memory ${i}`,
      content: `Thought ${i}`,
      speakerRole: (i % 3 === 0 ? 'human' : 'assistant') as 'human' | 'assistant',
      source: i % 2 === 0 ? 'noether-ledger' : 'obsidian',
      lobeId: i % 8,
      timestampUtc: `2026-12-${String((i % 28) + 1).padStart(2, '0')}T00:00:00Z`,
      tags: [`lobe-${i % 8}`],
    }));

    const g1 = buildGraph(sample, atlas, 4242);
    const g2 = buildGraph(sample, atlas, 4242);
    expect(g1.edges).toEqual(g2.edges);
    expect(g1.nodes[0].x).toBe(g2.nodes[0].x);

    const cross = g1.edges.filter((e) => e.kind === 'cross').length;
    expect(cross).toBeGreaterThanOrEqual(55);
    expect(cross).toBeLessThanOrEqual(68);
  });

  it('computes BFS shortest path for animated thought hops', () => {
    const adj = [[1, 2], [0, 3], [0, 3], [1, 2, 4], [3]];
    const path = bfsShortestPath(adj, 0, 4);
    expect(path.length).toBe(4);
    expect(path[0]).toBe(0);
    expect(path[path.length - 1]).toBe(4);
  });

  it('maps attention color mode differently for calm high-attention vs high sensory load', async () => {
    const { nodeHexColor } = await import('../Fallback2DRenderer');
    const base = {
      id: 'x', title: 't', content: 'c', speakerRole: 'human' as const, source: 'note',
      lobeId: 0, structureId: 0, timestampUtc: '2026-12-24T00:00:00Z', tags: [],
      parentIdx: -1, x: 0, y: 0, z: 0, birth: 0, lock: 0.2, era: 0.5,
    };
    const calm = nodeHexColor({ ...base, attentionScore: 2.5, sensoryLoad: 0.2 }, 'attention');
    const loud = nodeHexColor({ ...base, attentionScore: 2.5, sensoryLoad: 0.9 }, 'attention');
    expect(calm).not.toBe(loud);
    expect(loud).toContain('hsl(12,');
  });
});
