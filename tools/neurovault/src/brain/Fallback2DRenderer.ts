import type { BrainGraph, MemoryNode } from './graph';
import { LOBE_COLORS, SPEAKER_COLORS, SOURCE_COLORS } from './decoder';

export type ColorMode = 'lobe' | 'domain' | 'speaker' | 'source' | 'era' | 'structure' | 'attention';

export function nodeHexColor(n: MemoryNode, mode: ColorMode): string {
  switch (mode) {
    case 'lobe':
    case 'domain':
      return LOBE_COLORS[n.lobeId % LOBE_COLORS.length];
    case 'speaker':
      return SPEAKER_COLORS[n.speakerRole] ?? '#94a3b8';
    case 'source':
      return SOURCE_COLORS[n.source] ?? '#64748b';
    case 'era': {
      const h = 210 + Math.round((1 - n.era) * 140);
      return `hsl(${h}, 85%, 62%)`;
    }
    case 'structure': {
      const h = (n.structureId * 37) % 360;
      return `hsl(${h}, 78%, 60%)`;
    }
    case 'attention': {
      const attn = Math.min(1, Math.max(0, (n.attentionScore ?? 0.35) / 3.0));
      const load = Math.min(1, Math.max(0, n.sensoryLoad ?? 0.2));
      // Calm high-attention = bright teal/gold; high sensory load = soft coral.
      const hue = load >= 0.7 ? 12 : Math.round(190 - attn * 145);
      const light = Math.round(46 + attn * 24);
      return `hsl(${hue}, 82%, ${light}%)`;
    }
  }
}

/** Graceful 2D Canvas projection fallback when WebGL initialization fails. */
export class Fallback2DRenderer {
  private ctx: CanvasRenderingContext2D;
  private raf = 0;
  private angle = 0;
  private timeline = 1;
  private colorMode: ColorMode = 'lobe';
  private activePath = new Set<number>();

  constructor(
    private canvas: HTMLCanvasElement,
    private graph: BrainGraph,
    private onSelect: (node: MemoryNode | null) => void,
  ) {
    const ctx = canvas.getContext('2d');
    if (!ctx) throw new Error('2D canvas context unavailable');
    this.ctx = ctx;

    canvas.addEventListener('click', (ev) => {
      const rect = canvas.getBoundingClientRect();
      const mx = ev.clientX - rect.left;
      const my = ev.clientY - rect.top;
      const cx = rect.width / 2;
      const cy = rect.height / 2;
      const scale = Math.min(rect.width, rect.height) * 0.44;
      const cos = Math.cos(this.angle);
      const sin = Math.sin(this.angle);
      let best: MemoryNode | null = null;
      let bestD = 144;
      for (const n of this.graph.nodes) {
        if (n.birth > this.timeline) continue;
        const rx = n.x * cos - n.z * sin;
        const px = cx + rx * scale;
        const py = cy - n.y * scale;
        const d2 = (px - mx) * (px - mx) + (py - my) * (py - my);
        if (d2 < bestD) {
          bestD = d2;
          best = n;
        }
      }
      this.onSelect(best);
    });
  }

  setColorMode(mode: ColorMode): void {
    this.colorMode = mode;
  }

  setTimeline(t: number): void {
    this.timeline = t;
  }

  setPulsePath(path: number[]): void {
    this.activePath = new Set(path);
  }

  start(): void {
    const loop = () => {
      this.angle += 0.004;
      this.draw();
      this.raf = requestAnimationFrame(loop);
    };
    this.raf = requestAnimationFrame(loop);
  }

  dispose(): void {
    cancelAnimationFrame(this.raf);
  }

  private draw(): void {
    const { canvas, ctx } = this;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = canvas.clientWidth || 800;
    const h = canvas.clientHeight || 600;
    if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) {
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(h * dpr);
    }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);

    const cx = w / 2;
    const cy = h / 2;
    const scale = Math.min(w, h) * 0.44;
    const cos = Math.cos(this.angle);
    const sin = Math.sin(this.angle);

    ctx.lineWidth = 0.7;
    for (const e of this.graph.edges) {
      const a = this.graph.nodes[e.src];
      const b = this.graph.nodes[e.dst];
      if (!a || !b || a.birth > this.timeline || b.birth > this.timeline) continue;
      const ax = cx + (a.x * cos - a.z * sin) * scale;
      const ay = cy - a.y * scale;
      const bx = cx + (b.x * cos - b.z * sin) * scale;
      const by = cy - b.y * scale;
      const hot = this.activePath.has(e.src) && this.activePath.has(e.dst);
      ctx.strokeStyle = hot ? 'rgba(250, 204, 21, 0.85)' : 'rgba(148, 163, 184, 0.14)';
      ctx.beginPath();
      ctx.moveTo(ax, ay);
      ctx.lineTo(bx, by);
      ctx.stroke();
    }

    for (let i = 0; i < this.graph.nodes.length; i++) {
      const n = this.graph.nodes[i];
      if (n.birth > this.timeline) continue;
      const rx = n.x * cos - n.z * sin;
      const px = cx + rx * scale;
      const py = cy - n.y * scale;
      const r = this.activePath.has(i) ? 4.5 : 2.3;
      ctx.fillStyle = this.activePath.has(i) ? '#fde047' : nodeHexColor(n, this.colorMode);
      ctx.beginPath();
      ctx.arc(px, py, r, 0, Math.PI * 2);
      ctx.fill();
    }
  }
}
