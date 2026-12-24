export const NODE_VERTEX_SHADER = /* glsl */ `
  attribute vec3 aCloud;
  attribute vec3 aBrain;
  attribute vec3 aParent;
  attribute float aBirth;
  attribute float aLock;
  attribute float aCategory;
  attribute float aStructure;
  attribute vec3 aColor;
  attribute float aPulse;

  uniform float uTime;
  uniform float uMorph;
  uniform float uTimeline;
  uniform float uPixelRatio;
  uniform float uCalmMode;

  varying vec3 vColor;
  varying float vAlpha;

  void main() {
    float vis = smoothstep(aBirth - 0.04, aBirth + 0.02, uTimeline);
    float settle = smoothstep(aBirth, aLock, uMorph);
    vec3 base = mix(aCloud, aBrain, settle);

    // Subtle organic 3D breathing flow (damped by 70% when HSP Calm Mode is active).
    float calmAmp = mix(1.0, 0.3, uCalmMode);
    float calmSpd = mix(1.0, 0.35, uCalmMode);
    float wave = calmAmp * (0.008 * sin(uTime * 1.4 * calmSpd + aBrain.x * 7.0 + aCategory * 1.7)
               + 0.006 * cos(uTime * 1.1 * calmSpd + aBrain.z * 6.5 + aStructure * 0.4));
    vec3 pos = base + vec3(wave * 0.7, wave, wave * 0.5);

    vec4 mvPos = modelViewMatrix * vec4(pos, 1.0);
    gl_Position = projectionMatrix * mvPos;

    float dist = max(0.8, -mvPos.z);
    float size = (20.0 + aPulse * 24.0 * calmAmp) * uPixelRatio / dist;
    gl_PointSize = clamp(size * vis, 0.0, 26.0 * uPixelRatio);

    vColor = mix(aColor, vec3(1.0, 0.98, 0.92), clamp(aPulse * 0.85 * calmAmp, 0.0, 1.0));
    vAlpha = vis * mix(0.62 + 0.38 * aPulse, 0.48 + 0.22 * aPulse, uCalmMode);
  }
`;

export const NODE_FRAGMENT_SHADER = /* glsl */ `
  varying vec3 vColor;
  varying float vAlpha;

  void main() {
    vec2 c = gl_PointCoord - vec2(0.5);
    float r = length(c);
    if (r > 0.5) discard;
    float glow = pow(1.0 - r * 2.0, 2.2);
    gl_FragColor = vec4(vColor * (1.1 + glow * 0.5), glow * vAlpha);
  }
`;

export const EDGE_VERTEX_SHADER = /* glsl */ `
  attribute float aBirth;
  attribute vec3 aColor;
  attribute float aPulse;

  uniform float uTimeline;
  uniform float uCalmMode;

  varying vec3 vColor;
  varying float vAlpha;

  void main() {
    float vis = smoothstep(aBirth - 0.04, aBirth + 0.02, uTimeline);
    float calmAmp = mix(1.0, 0.35, uCalmMode);
    gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0);
    vColor = mix(aColor, vec3(1.0, 0.95, 0.75), clamp(aPulse * calmAmp, 0.0, 1.0));
    vAlpha = vis * (mix(0.09, 0.06, uCalmMode) + aPulse * 0.72 * calmAmp);
  }
`;

export const EDGE_FRAGMENT_SHADER = /* glsl */ `
  varying vec3 vColor;
  varying float vAlpha;

  void main() {
    gl_FragColor = vec4(vColor, vAlpha);
  }
`;
