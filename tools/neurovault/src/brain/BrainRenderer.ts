import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import type { BrainPoint } from './decoder';
import type { BrainGraph, MemoryNode } from './graph';
import { mulberry32 } from './graph';
import { EDGE_FRAGMENT_SHADER, EDGE_VERTEX_SHADER, NODE_FRAGMENT_SHADER, NODE_VERTEX_SHADER } from './shaders';
import { Fallback2DRenderer, nodeHexColor, type ColorMode } from './Fallback2DRenderer';

export interface BrainRendererOptions {
  canvas: HTMLCanvasElement;
  atlas: BrainPoint[];
  graph: BrainGraph;
  onSelect: (node: MemoryNode | null, index: number) => void;
  onHover?: (node: MemoryNode | null) => void;
}

/**
 * High-FPS clean-room 3D Anatomical Brain Visualizer built on Three.js custom GLSL shaders
 * with OrbitControls, raycasting, Web Worker BFS thought hops, and automatic 2D Canvas fallback.
 */
export class BrainRenderer {
  private renderer?: THREE.WebGLRenderer;
  private scene?: THREE.Scene;
  private camera?: THREE.PerspectiveCamera;
  private controls?: OrbitControls;
  private nodeGeom?: THREE.BufferGeometry;
  private nodeMat?: THREE.ShaderMaterial;
  private edgeGeom?: THREE.BufferGeometry;
  private edgeMat?: THREE.ShaderMaterial;
  private fallback?: Fallback2DRenderer;
  private worker?: Worker;
  private raf = 0;
  private startMs = performance.now();
  private timeline = 1;
  private colorMode: ColorMode = 'lobe';
  private activePath: number[] = [];
  private hopPhase = 0;
  private isWebGL = false;
  private raycaster = new THREE.Raycaster();
  private pointer = new THREE.Vector2();
  private reqSeq = 0;
  private nodePulseArr?: Float32Array;
  private edgePulseArr?: Float32Array;
  private graph: BrainGraph;
  private opts: BrainRendererOptions;

  constructor(opts: BrainRendererOptions) {
    this.opts = opts;
    this.graph = opts.graph;

    try {
      this.initWebGL();
      this.isWebGL = true;
    } catch {
      this.isWebGL = false;
      this.fallback = new Fallback2DRenderer(opts.canvas, opts.graph, (n) => {
        const idx = n ? this.graph.nodes.indexOf(n) : -1;
        opts.onSelect(n, idx);
      });
      this.fallback.start();
    }

    try {
      this.worker = new Worker(new URL('../workers/bfsWorker.ts', import.meta.url), { type: 'module' });
      this.worker.postMessage({ type: 'init', adjacency: this.graph.adjacency });
      this.worker.onmessage = (ev: MessageEvent<{ type: string; path: number[] }>) => {
        if (ev.data.type === 'path' && ev.data.path.length > 0) {
          this.activePath = ev.data.path;
          this.hopPhase = 0;
          this.fallback?.setPulsePath(this.activePath);
        }
      };
    } catch {
      // Workers optional in minimal test/embed sandboxes.
    }
  }

  public get usingWebGL(): boolean {
    return this.isWebGL;
  }

  public setColorMode(mode: ColorMode): void {
    this.colorMode = mode;
    if (this.fallback) {
      this.fallback.setColorMode(mode);
      return;
    }
    this.recomputeColors();
  }

  public setTimeline(t: number): void {
    this.timeline = Math.max(0, Math.min(1, t));
    if (this.nodeMat) this.nodeMat.uniforms.uTimeline.value = this.timeline;
    if (this.edgeMat) this.edgeMat.uniforms.uTimeline.value = this.timeline;
    this.fallback?.setTimeline(this.timeline);
  }

  public setCalmMode(on: boolean): void {
    const val = on ? 1.0 : 0.0;
    if (this.nodeMat) this.nodeMat.uniforms.uCalmMode.value = val;
    if (this.edgeMat) this.edgeMat.uniforms.uCalmMode.value = val;
    if (this.controls) this.controls.autoRotateSpeed = on ? 0.14 : 0.45;
  }

  public triggerThoughtHop(startIdx?: number, goalIdx?: number): void {
    const n = this.graph.nodes.length;
    if (n < 2) return;
    const s = startIdx ?? Math.floor(Math.random() * n);
    const g = goalIdx ?? (s + Math.max(1, Math.floor(n / 3))) % n;
    if (this.worker) {
      this.worker.postMessage({ type: 'path', reqId: ++this.reqSeq, start: s, goal: g });
    }
  }

  public dispose(): void {
    cancelAnimationFrame(this.raf);
    this.worker?.terminate();
    this.controls?.dispose();
    this.nodeGeom?.dispose();
    this.nodeMat?.dispose();
    this.edgeGeom?.dispose();
    this.edgeMat?.dispose();
    this.renderer?.dispose();
    this.fallback?.dispose();
  }

  private initWebGL(): void {
    const { canvas, atlas, graph } = this.opts;
    const dpr = Math.min(window.devicePixelRatio || 1, 3);
    const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true });
    renderer.setPixelRatio(dpr);
    renderer.setSize(canvas.clientWidth || window.innerWidth, canvas.clientHeight || window.innerHeight, false);

    const scene = new THREE.Scene();
    const camera = new THREE.PerspectiveCamera(
      46,
      (canvas.clientWidth || window.innerWidth) / Math.max(1, canvas.clientHeight || window.innerHeight),
      0.05,
      100,
    );
    camera.position.set(1.85, 0.55, 2.05);

    const controls = new OrbitControls(camera, canvas);
    controls.enableDamping = true;
    controls.dampingFactor = 0.06;
    controls.autoRotate = true;
    controls.autoRotateSpeed = 0.45;
    controls.minDistance = 0.7;
    controls.maxDistance = 5.5;

    // 1. Subtle anatomical point-cloud shell (20,000 CC BY-SA 4.0 / atlas points).
    const shellPos = new Float32Array(atlas.length * 3);
    for (let i = 0; i < atlas.length; i++) {
      shellPos[i * 3] = atlas[i].x;
      shellPos[i * 3 + 1] = atlas[i].y;
      shellPos[i * 3 + 2] = atlas[i].z;
    }
    const shellGeom = new THREE.BufferGeometry();
    shellGeom.setAttribute('position', new THREE.BufferAttribute(shellPos, 3));
    const shellMat = new THREE.PointsMaterial({
      color: 0x64748b,
      size: 0.011,
      transparent: true,
      opacity: 0.16,
      depthWrite: false,
      blending: THREE.AdditiveBlending,
    });
    scene.add(new THREE.Points(shellGeom, shellMat));

    // 2. Interactive memory nodes with custom GLSL ShaderMaterial.
    const count = graph.nodes.length;
    const rng = mulberry32(9001);
    const positions = new Float32Array(count * 3);
    const aCloud = new Float32Array(count * 3);
    const aBrain = new Float32Array(count * 3);
    const aParent = new Float32Array(count * 3);
    const aBirth = new Float32Array(count);
    const aLock = new Float32Array(count);
    const aCategory = new Float32Array(count);
    const aStructure = new Float32Array(count);
    const aColor = new Float32Array(count * 3);
    const aPulse = new Float32Array(count);

    for (let i = 0; i < count; i++) {
      const n = graph.nodes[i];
      positions[i * 3] = n.x;
      positions[i * 3 + 1] = n.y;
      positions[i * 3 + 2] = n.z;
      aBrain[i * 3] = n.x;
      aBrain[i * 3 + 1] = n.y;
      aBrain[i * 3 + 2] = n.z;
      // Scattered initial cloud sphere for smooth intro morph.
      const rad = 1.4 + rng() * 0.9;
      const th = rng() * Math.PI * 2;
      const ph = Math.acos(2 * rng() - 1);
      aCloud[i * 3] = rad * Math.sin(ph) * Math.cos(th);
      aCloud[i * 3 + 1] = rad * Math.cos(ph);
      aCloud[i * 3 + 2] = rad * Math.sin(ph) * Math.sin(th);
      const p = n.parentIdx >= 0 ? graph.nodes[n.parentIdx] : n;
      aParent[i * 3] = p.x;
      aParent[i * 3 + 1] = p.y;
      aParent[i * 3 + 2] = p.z;
      aBirth[i] = n.birth;
      aLock[i] = n.lock;
      aCategory[i] = n.lobeId;
      aStructure[i] = n.structureId;
    }

    const nodeGeom = new THREE.BufferGeometry();
    nodeGeom.setAttribute('position', new THREE.BufferAttribute(positions, 3));
    nodeGeom.setAttribute('aCloud', new THREE.BufferAttribute(aCloud, 3));
    nodeGeom.setAttribute('aBrain', new THREE.BufferAttribute(aBrain, 3));
    nodeGeom.setAttribute('aParent', new THREE.BufferAttribute(aParent, 3));
    nodeGeom.setAttribute('aBirth', new THREE.BufferAttribute(aBirth, 1));
    nodeGeom.setAttribute('aLock', new THREE.BufferAttribute(aLock, 1));
    nodeGeom.setAttribute('aCategory', new THREE.BufferAttribute(aCategory, 1));
    nodeGeom.setAttribute('aStructure', new THREE.BufferAttribute(aStructure, 1));
    nodeGeom.setAttribute('aColor', new THREE.BufferAttribute(aColor, 3));
    nodeGeom.setAttribute('aPulse', new THREE.BufferAttribute(aPulse, 1));

    const nodeMat = new THREE.ShaderMaterial({
      vertexShader: NODE_VERTEX_SHADER,
      fragmentShader: NODE_FRAGMENT_SHADER,
      transparent: true,
      depthTest: false,
      blending: THREE.AdditiveBlending,
      uniforms: {
        uTime: { value: 0 },
        uMorph: { value: 0 },
        uTimeline: { value: 1 },
        uPixelRatio: { value: dpr },
        uCalmMode: { value: 0 },
      },
    });
    const points = new THREE.Points(nodeGeom, nodeMat);
    scene.add(points);

    // 3. Connections as THREE.LineSegments with custom GLSL ShaderMaterial.
    const eCount = graph.edges.length;
    const ePos = new Float32Array(eCount * 6);
    const eBirth = new Float32Array(eCount * 2);
    const eColor = new Float32Array(eCount * 6);
    const ePulse = new Float32Array(eCount * 2);

    for (let i = 0; i < eCount; i++) {
      const e = graph.edges[i];
      const a = graph.nodes[e.src];
      const b = graph.nodes[e.dst];
      ePos[i * 6] = a.x;
      ePos[i * 6 + 1] = a.y;
      ePos[i * 6 + 2] = a.z;
      ePos[i * 6 + 3] = b.x;
      ePos[i * 6 + 4] = b.y;
      ePos[i * 6 + 5] = b.z;
      const mb = Math.max(a.birth, b.birth);
      eBirth[i * 2] = mb;
      eBirth[i * 2 + 1] = mb;
    }

    const edgeGeom = new THREE.BufferGeometry();
    edgeGeom.setAttribute('position', new THREE.BufferAttribute(ePos, 3));
    edgeGeom.setAttribute('aBirth', new THREE.BufferAttribute(eBirth, 1));
    edgeGeom.setAttribute('aColor', new THREE.BufferAttribute(eColor, 3));
    edgeGeom.setAttribute('aPulse', new THREE.BufferAttribute(ePulse, 1));

    const edgeMat = new THREE.ShaderMaterial({
      vertexShader: EDGE_VERTEX_SHADER,
      fragmentShader: EDGE_FRAGMENT_SHADER,
      transparent: true,
      depthTest: false,
      blending: THREE.AdditiveBlending,
      uniforms: {
        uTimeline: { value: 1 },
        uCalmMode: { value: 0 },
      },
    });
    scene.add(new THREE.LineSegments(edgeGeom, edgeMat));

    this.renderer = renderer;
    this.scene = scene;
    this.camera = camera;
    this.controls = controls;
    this.nodeGeom = nodeGeom;
    this.nodeMat = nodeMat;
    this.edgeGeom = edgeGeom;
    this.edgeMat = edgeMat;
    this.nodePulseArr = aPulse;
    this.edgePulseArr = ePulse;
    this.recomputeColors();

    // Pointer raycasting (click & hover).
    this.raycaster.params.Points = { threshold: 0.055 };
    canvas.addEventListener('pointermove', (ev) => {
      if (!this.opts.onHover) return;
      const hit = this.pickNode(ev, points);
      this.opts.onHover(hit >= 0 ? this.graph.nodes[hit] : null);
    });
    canvas.addEventListener('click', (ev) => {
      const hit = this.pickNode(ev, points);
      if (hit >= 0) {
        controls.autoRotate = false;
        this.opts.onSelect(this.graph.nodes[hit], hit);
        this.triggerThoughtHop(hit);
      } else {
        this.opts.onSelect(null, -1);
      }
    });

    window.addEventListener('resize', () => this.onResize());
    this.animate();
  }

  private pickNode(ev: PointerEvent | MouseEvent, points: THREE.Points): number {
    if (!this.camera) return -1;
    const rect = this.opts.canvas.getBoundingClientRect();
    this.pointer.x = ((ev.clientX - rect.left) / rect.width) * 2 - 1;
    this.pointer.y = -((ev.clientY - rect.top) / rect.height) * 2 + 1;
    this.raycaster.setFromCamera(this.pointer, this.camera);
    const hits = this.raycaster.intersectObject(points);
    if (hits.length === 0) return -1;
    const idx = hits[0].index ?? -1;
    if (idx >= 0 && this.graph.nodes[idx]?.birth <= this.timeline) return idx;
    return -1;
  }

  private recomputeColors(): void {
    if (!this.nodeGeom || !this.edgeGeom) return;
    const cAttr = this.nodeGeom.getAttribute('aColor') as THREE.BufferAttribute;
    const ecAttr = this.edgeGeom.getAttribute('aColor') as THREE.BufferAttribute;
    const tmp = new THREE.Color();
    for (let i = 0; i < this.graph.nodes.length; i++) {
      tmp.set(nodeHexColor(this.graph.nodes[i], this.colorMode));
      cAttr.setXYZ(i, tmp.r, tmp.g, tmp.b);
    }
    for (let i = 0; i < this.graph.edges.length; i++) {
      const e = this.graph.edges[i];
      tmp.set(nodeHexColor(this.graph.nodes[e.src], this.colorMode));
      ecAttr.setXYZ(i * 2, tmp.r, tmp.g, tmp.b);
      tmp.set(nodeHexColor(this.graph.nodes[e.dst], this.colorMode));
      ecAttr.setXYZ(i * 2 + 1, tmp.r, tmp.g, tmp.b);
    }
    cAttr.needsUpdate = true;
    ecAttr.needsUpdate = true;
  }

  private onResize(): void {
    if (!this.renderer || !this.camera) return;
    const w = this.opts.canvas.clientWidth || window.innerWidth;
    const h = Math.max(1, this.opts.canvas.clientHeight || window.innerHeight);
    this.camera.aspect = w / h;
    this.camera.updateProjectionMatrix();
    this.renderer.setSize(w, h, false);
  }

  private animate = (): void => {
    this.raf = requestAnimationFrame(this.animate);
    if (!this.renderer || !this.scene || !this.camera || !this.controls || !this.nodeMat) return;
    const elapsed = (performance.now() - this.startMs) / 1000;
    this.nodeMat.uniforms.uTime.value = elapsed;
    this.nodeMat.uniforms.uMorph.value = Math.min(1, elapsed / 2.2);

    // Animate glowing thought-hop pulse traveling along BFS path.
    if (this.activePath.length > 1 && this.nodePulseArr && this.edgePulseArr && this.nodeGeom && this.edgeGeom) {
      this.nodePulseArr.fill(0);
      this.edgePulseArr.fill(0);
      this.hopPhase = (this.hopPhase + 0.045) % this.activePath.length;
      const curIdx = Math.floor(this.hopPhase);
      const activeNode = this.activePath[curIdx];
      this.nodePulseArr[activeNode] = 1.0;
      const prevNode = curIdx > 0 ? this.activePath[curIdx - 1] : -1;
      for (let i = 0; i < this.graph.edges.length; i++) {
        const e = this.graph.edges[i];
        if ((e.src === prevNode && e.dst === activeNode) || (e.dst === prevNode && e.src === activeNode)) {
          this.edgePulseArr[i * 2] = 1.0;
          this.edgePulseArr[i * 2 + 1] = 1.0;
        }
      }
      (this.nodeGeom.getAttribute('aPulse') as THREE.BufferAttribute).needsUpdate = true;
      (this.edgeGeom.getAttribute('aPulse') as THREE.BufferAttribute).needsUpdate = true;
    }

    this.controls.update();
    this.renderer.render(this.scene, this.camera);
  };
}
