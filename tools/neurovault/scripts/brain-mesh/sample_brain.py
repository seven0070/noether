#!/usr/bin/env python3
"""
Clean-room anatomical brain point-cloud sampler for NeuroVault ("Noether's Brain").

Supports two modes:
  1. Mesh sampling (`--input-dir <dir>`): samples 20,000 surface points uniformly
     from public Z-Anatomy / BodyParts3D segmented brain .obj meshes (CC BY-SA 4.0).
  2. Default procedural anatomical atlas: generates a clean-room 20,000-point
     bilateral 3D anatomical brain surface across all 8 lobes and 24 sub-structures
     (cortical gyri folding, longitudinal fissure, temporal lobes, cerebellum folia,
     and tapered brainstem) so the visualizer works immediately with zero external downloads.

Output format (compact 8-byte little-endian binary record, 160,000 bytes total):
  - int16 x, y, z   normalized to [-32767, 32767] (divide by 32767 on load)
  - uint8 lobe_id   0..7 (Prefrontal, Frontal, Parietal, Occipital, Temporal, Limbic, Cerebellum, Brainstem)
  - uint8 struct_id 0..23 named anatomical sub-structure index
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import struct
from pathlib import Path

TOTAL_POINTS = 20_000

LOBES = [
    {"id": 0, "name": "Prefrontal", "noether_role": "Infinite Lean 4 Theorems & Conjectures"},
    {"id": 1, "name": "Frontal", "noether_role": "Combinatorics (Ramsey, van der Waerden, Rado)"},
    {"id": 2, "name": "Parietal", "noether_role": "Algebra & Autonomous Q-SOS Synthesis"},
    {"id": 3, "name": "Occipital", "noether_role": "Visual Graph & Noether-Core Translation"},
    {"id": 4, "name": "Temporal", "noether_role": "Living Files, Notes & Conversations"},
    {"id": 5, "name": "Limbic", "noether_role": "Failure Memory & Counterexample Refutations"},
    {"id": 6, "name": "Cerebellum", "noether_role": "Frozen TCB Verification (DRAT / Kernel)"},
    {"id": 7, "name": "Brainstem", "noether_role": "SHA-256 Ledger Genesis & OpenTimestamps"},
]

STRUCTURES = [
    # 0 Prefrontal
    ("Orbitofrontal Cortex", 0), ("Dorsolateral Prefrontal", 0), ("Anterior Prefrontal Pole", 0),
    # 1 Frontal
    ("Superior Frontal Gyrus", 1), ("Middle Frontal Gyrus", 1), ("Precentral Motor Strip", 1),
    # 2 Parietal
    ("Postcentral Sensory Gyrus", 2), ("Superior Parietal Lobule", 2), ("Intraparietal Sulcus", 2),
    # 3 Occipital
    ("Primary Visual Cortex (V1)", 3), ("Cuneus", 3), ("Lateral Occipital Gyrus", 3),
    # 4 Temporal
    ("Superior Temporal Gyrus", 4), ("Middle Temporal Gyrus", 4), ("Temporal Pole", 4),
    # 5 Limbic
    ("Hippocampus", 5), ("Amygdala", 5), ("Cingulate Cortex", 5),
    # 6 Cerebellum
    ("Cerebellar Hemisphere L", 6), ("Cerebellar Hemisphere R", 6), ("Cerebellar Vermis", 6),
    # 7 Brainstem
    ("Midbrain", 7), ("Pons", 7), ("Medulla Oblongata", 7),
]


def load_obj_triangles(path: Path) -> list[tuple[tuple[float, float, float], ...]]:
    verts: list[tuple[float, float, float]] = []
    tris = []
    for line in path.read_text(encoding="utf-8", errors="ignore").splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "v" and len(parts) >= 4:
            verts.append((float(parts[1]), float(parts[2]), float(parts[3])))
        elif parts[0] == "f" and len(parts) >= 4:
            idxs = [int(tok.split("/")[0]) - 1 for tok in parts[1:]]
            for k in range(1, len(idxs) - 1):
                tris.append((verts[idxs[0]], verts[idxs[k]], verts[idxs[k + 1]]))
    return tris


def sample_triangle(tri, rng: random.Random) -> tuple[float, float, float]:
    a, b, c = tri
    r1 = math.sqrt(rng.random())
    r2 = rng.random()
    u = 1.0 - r1
    v = r1 * (1.0 - r2)
    w = r1 * r2
    return (
        u * a[0] + v * b[0] + w * c[0],
        u * a[1] + v * b[1] + w * c[1],
        u * a[2] + v * b[2] + w * c[2],
    )


def classify_lobe_and_structure(x: float, y: float, z: float) -> tuple[int, int]:
    # Normalized brain coordinates: +z = anterior (front), +y = superior (top), x = left/right.
    if y < -0.28 and abs(x) < 0.24 and z > -0.28 and z < 0.16:
        if y > -0.45:
            return 7, 21  # Midbrain
        elif y > -0.62:
            return 7, 22  # Pons
        return 7, 23      # Medulla
    if y < -0.10 and z < -0.18:
        if abs(x) < 0.12:
            return 6, 20  # Vermis
        return 6, (18 if x < 0 else 19)
    # Deep medial limbic structures
    if abs(x) < 0.24 and y > -0.18 and y < 0.24 and z > -0.22 and z < 0.26:
        if y < -0.02 and z > 0.04:
            return 5, 16  # Amygdala
        if y < 0.06:
            return 5, 15  # Hippocampus
        return 5, 17      # Cingulate
    if z > 0.42:
        if y < 0.05:
            return 0, 0
        if z > 0.62:
            return 0, 2
        return 0, 1
    if z > 0.02 and y >= 0.08:
        if y > 0.36:
            return 1, 3
        if z < 0.16:
            return 1, 5
        return 1, 4
    if y < 0.08 and z > -0.34 and z <= 0.38:
        if z > 0.20:
            return 4, 14
        if y > -0.06:
            return 4, 12
        return 4, 13
    if z <= -0.34:
        if y > 0.12:
            return 3, 10
        if abs(x) < 0.25:
            return 3, 9
        return 3, 11
    # Parietal
    if z > -0.06:
        return 2, 6
    if y > 0.34:
        return 2, 7
    return 2, 8


def generate_procedural_brain(total: int, seed: int) -> list[tuple[float, float, float, int, int]]:
    rng = random.Random(seed)
    pts: list[tuple[float, float, float, int, int]] = []

    n_cortex = int(total * 0.72)      # 14,400 cortical hemispheres
    n_limbic = int(total * 0.08)      # 1,600 deep limbic
    n_cereb = int(total * 0.13)       # 2,600 cerebellum
    n_stem = total - n_cortex - n_limbic - n_cereb  # 1,400 brainstem

    # 1. Bilateral cerebral cortex with longitudinal fissure & cortical gyri folding
    for i in range(n_cortex):
        hemi = -1.0 if (i % 2 == 0) else 1.0
        u = rng.random() * math.pi
        v = rng.random() * 2.0 * math.pi
        sx = math.sin(u) * math.cos(v)
        sy = math.cos(u)
        sz = math.sin(u) * math.sin(v)

        # Push each hemisphere laterally to carve a crisp longitudinal fissure
        x = hemi * (0.045 + abs(sx) * 0.56)
        y = sy * 0.48 + 0.14
        z = sz * 0.76 + 0.02

        # Slight temporal lobe bulge inferior-laterally
        if y < 0.08 and z > -0.30 and z < 0.35:
            x *= 1.12
            y -= 0.06 * math.exp(-((z - 0.02) / 0.28) ** 2)

        # Taper anterior frontal pole & posterior occipital pole subtly
        pole_scale = 0.86 + 0.14 * (1.0 - min(1.0, abs(z) / 0.82))
        x *= pole_scale

        # Subtle cortical gyri/sulci folding waves
        gyri = (
            0.024 * math.sin(13.0 * x + 9.0 * z)
            + 0.020 * math.cos(11.0 * y - 12.0 * z)
            + 0.012 * math.sin(19.0 * x * z + 7.0 * y)
        )
        # Keep inside smooth cortical shell
        r_shell = 0.94 + 0.06 * rng.random()
        x = x * r_shell + gyri * (0.5 if abs(x) > 0.08 else 0.1)
        y = y * r_shell + gyri * 0.65
        z = z * r_shell + gyri * 0.45

        lobe, struct_id = classify_lobe_and_structure(x, y, z)
        pts.append((x, y, z, lobe, struct_id))

    # 2. Inner Limbic system (hippocampal C-arches, amygdalae, cingulate ring)
    for i in range(n_limbic):
        hemi = -1.0 if (i % 2 == 0) else 1.0
        t = rng.random() * math.pi * 1.45 - 0.35
        r_tube = 0.03 + 0.025 * rng.random()
        phi = rng.random() * 2.0 * math.pi
        if i % 3 == 0:
            # Cingulate arch
            x = hemi * (0.06 + 0.05 * math.cos(phi))
            y = 0.18 + 0.13 * math.sin(t) + r_tube * 0.4 * math.sin(phi)
            z = 0.18 * math.cos(t) + r_tube * 0.4 * math.cos(phi)
            pts.append((x, y, z, 5, 17))
        elif i % 3 == 1:
            # Hippocampus
            x = hemi * (0.14 + 0.03 * math.sin(t) + r_tube * math.cos(phi))
            y = -0.05 + 0.07 * math.sin(t) + r_tube * 0.5 * math.sin(phi)
            z = -0.05 + 0.17 * math.cos(t)
            pts.append((x, y, z, 5, 15))
        else:
            # Amygdala nuclei
            x = hemi * (0.15 + rng.gauss(0, 0.025))
            y = -0.08 + rng.gauss(0, 0.022)
            z = 0.10 + rng.gauss(0, 0.025)
            pts.append((x, y, z, 5, 16))

    # 3. Cerebellum (bilateral inferior-posterior hemispheres with horizontal folia)
    for i in range(n_cereb):
        hemi = -1.0 if (i % 2 == 0) else 1.0
        u = rng.random() * math.pi
        v = rng.random() * 2.0 * math.pi
        sx = math.sin(u) * math.cos(v)
        sy = math.cos(u)
        sz = math.sin(u) * math.sin(v)
        folia = 0.014 * math.sin(36.0 * sy)
        x = hemi * (0.16 + sx * 0.17) + folia * 0.25
        y = -0.34 + sy * 0.16
        z = -0.38 + sz * 0.19 + folia * 0.5
        sid = 20 if abs(x) < 0.09 else (18 if x < 0 else 19)
        pts.append((x, y, z, 6, sid))

    # 4. Brainstem (midbrain -> pons bulge -> medulla taper)
    for _ in range(n_stem):
        t = rng.random()  # 0 = top (midbrain), 1 = bottom (medulla)
        theta = rng.random() * 2.0 * math.pi
        y = -0.18 - t * 0.68
        pons_bulge = 0.055 * math.exp(-((t - 0.42) / 0.18) ** 2)
        radius = (0.11 - 0.045 * t + pons_bulge) * (0.85 + 0.15 * rng.random())
        z_curve = -0.08 - 0.08 * t + 0.03 * math.sin(t * math.pi)
        x = radius * math.cos(theta)
        z = z_curve + radius * math.sin(theta) * (1.2 if pons_bulge > 0.02 else 1.0)
        sid = 21 if t < 0.30 else (22 if t < 0.65 else 23)
        pts.append((x, y, z, 7, sid))

    return pts


def sample_from_obj_dir(input_dir: Path, total: int, seed: int) -> list[tuple[float, float, float, int, int]]:
    rng = random.Random(seed)
    all_tris = []
    for obj_path in sorted(input_dir.rglob("*.obj")):
        all_tris.extend(load_obj_triangles(obj_path))
    if not all_tris:
        raise RuntimeError(f"no .obj triangles found in {input_dir}")
    raw = [sample_triangle(rng.choice(all_tris), rng) for _ in range(total)]
    # Normalize bounding box into [-0.95, 0.95]
    xs = [p[0] for p in raw]
    ys = [p[1] for p in raw]
    zs = [p[2] for p in raw]
    cx, cy, cz = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2, (min(zs) + max(zs)) / 2
    scale = max(max(xs) - min(xs), max(ys) - min(ys), max(zs) - min(zs)) / 1.85
    if scale <= 0:
        scale = 1.0
    out = []
    for x, y, z in raw:
        nx, ny, nz = (x - cx) / scale, (y - cy) / scale, (z - cz) / scale
        lobe, sid = classify_lobe_and_structure(nx, ny, nz)
        out.append((nx, ny, nz, lobe, sid))
    return out


def pack_points(pts: list[tuple[float, float, float, int, int]]) -> bytes:
    buf = bytearray(len(pts) * 8)
    for i, (x, y, z, lobe, sid) in enumerate(pts):
        ix = max(-32767, min(32767, int(round(x * 32767.0))))
        iy = max(-32767, min(32767, int(round(y * 32767.0))))
        iz = max(-32767, min(32767, int(round(z * 32767.0))))
        struct.pack_into("<hhhBB", buf, i * 8, ix, iy, iz, lobe & 0xFF, sid & 0xFF)
    return bytes(buf)


def main() -> None:
    parser = argparse.ArgumentParser(description="Sample 20,000 anatomical brain points into compact 8-byte binary format.")
    parser.add_argument("--input-dir", type=Path, default=None, help="Optional folder of CC BY-SA 4.0 Z-Anatomy / BodyParts3D .obj meshes")
    parser.add_argument("--out", type=Path, default=Path("src/assets/brain_20k.bin"))
    parser.add_argument("--attribution", type=Path, default=Path("src/assets/attribution.json"))
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    if args.input_dir is not None:
        pts = sample_from_obj_dir(args.input_dir, TOTAL_POINTS, args.seed)
        source_mode = f"obj_mesh:{args.input_dir}"
    else:
        pts = generate_procedural_brain(TOTAL_POINTS, args.seed)
        source_mode = "procedural_anatomical_atlas"

    blob = pack_points(pts)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(blob)

    counts = {str(l["id"]): 0 for l in LOBES}
    for _, _, _, lobe, _ in pts:
        counts[str(lobe)] += 1

    meta = {
        "asset": "brain_20k.bin",
        "points": len(pts),
        "bytes_per_point": 8,
        "total_bytes": len(blob),
        "format": "<hhhBB (int16 x,y,z / 32767, uint8 lobe_id, uint8 structure_id)",
        "source_mode": source_mode,
        "attribution": [
            {
                "name": "Z-Anatomy",
                "license": "CC BY-SA 4.0",
                "url": "https://www.z-anatomy.com/",
                "note": "Anatomical terminology & lobe segmentation convention for mesh sampling."
            },
            {
                "name": "BodyParts3D",
                "license": "CC BY-SA 2.1 JP / CC BY-SA 4.0",
                "url": "https://lifesciencedb.jp/bp3d/",
                "note": "Supported segmented brain mesh source via --input-dir."
            }
        ],
        "lobes": LOBES,
        "structures": [{"id": i, "name": n, "lobe_id": l} for i, (n, l) in enumerate(STRUCTURES)],
        "lobe_point_counts": counts,
    }
    args.attribution.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.out} ({len(pts)} points, {len(blob)} bytes, mode={source_mode})")


if __name__ == "__main__":
    main()
