#!/usr/bin/env python3
"""
Noether -> NVIDIA PersonaPlex One-Way Voice Bridge ("Code Speaks").

Strictly external to Noether's zero-dependency Go core.
Subscribes to Noether's one-way SSE narration stream (`/events/narrate`)
and renders customizable spoken audio briefs using either:
  1. NVIDIA PersonaPlex (`moshi.offline` with custom `--voice-prompt` + pinned persona role), or
  2. Print-only dry-run mode (`--dry-run`) for testing without a GPU.

Usage:
  python3 bridge.py --url http://127.0.0.1:8765/events/narrate \
      --voice-prompt NATF2.pt --persona referee --out-dir ./voice_clips
"""

import argparse
import json
import os
import subprocess
import sys
import urllib.request

PERSONA_PROMPTS = {
    "simple": (
        "You are Noether, a calm and clear mathematical narrator. "
        "Read the verified mathematical update below in plain everyday English. "
        "Do not invent extra claims."
    ),
    "referee": (
        "You are Noether in Strict Referee mode. "
        "Read the verified mathematical verdict crisply and accurately, preserving "
        "epistemic labels (PROVED, REFUTED, BOUNDED, UNKNOWN) and novelty caveats."
    ),
    "researcher": (
        "You are Noether in Lab Briefing mode. "
        "Deliver a concise spoken technical summary of the solver result and certificate."
    ),
}


def synthesize_with_personaplex(
    spoken: str,
    voice_prompt: str,
    persona: str,
    input_wav: str,
    out_wav: str,
    cpu_offload: bool,
) -> int:
    role = PERSONA_PROMPTS.get(persona, PERSONA_PROMPTS["simple"])
    full_prompt = f"{role}\n\nAnnounce verbatim: {spoken}"
    cmd = [
        sys.executable,
        "-m",
        "moshi.offline",
        "--voice-prompt",
        voice_prompt,
        "--text-prompt",
        full_prompt,
        "--input-wav",
        input_wav,
        "--output-wav",
        out_wav,
    ]
    if cpu_offload:
        cmd.append("--cpu-offload")
    return subprocess.run(cmd, check=False).returncode


def stream_events(url: str):
    req = urllib.request.Request(url, headers={"Accept": "text/event-stream"})
    with urllib.request.urlopen(req) as resp:
        event_name = "message"
        for raw_line in resp:
            line = raw_line.decode("utf-8", errors="replace").rstrip("\r\n")
            if line.startswith("event:"):
                event_name = line[len("event:") :].strip()
            elif line.startswith("data:"):
                payload = line[len("data:") :].strip()
                if payload:
                    try:
                        yield event_name, json.loads(payload)
                    except json.JSONDecodeError:
                        continue


def main() -> int:
    ap = argparse.ArgumentParser(description="Noether One-Way Voice Bridge for NVIDIA PersonaPlex")
    ap.add_argument("--url", default="http://127.0.0.1:8765/events/narrate", help="Noether SSE narration URL")
    ap.add_argument("--voice-prompt", default="NATF2.pt", help="PersonaPlex voice prompt embedding (e.g. NATF2.pt, NATM1.pt)")
    ap.add_argument("--persona", default="simple", choices=["simple", "referee", "researcher"])
    ap.add_argument("--input-wav", default="silence_5s.wav", help="Silent/carrier input WAV for moshi.offline")
    ap.add_argument("--out-dir", default="./noether_voice_out", help="Directory for rendered WAV clips")
    ap.add_argument("--cpu-offload", action="store_true", help="Pass --cpu-offload to PersonaPlex")
    ap.add_argument("--dry-run", action="store_true", help="Print narration events without invoking PersonaPlex")
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    print(f"[noether-voice] Subscribing to {args.url} (voice={args.voice_prompt}, persona={args.persona}, dry_run={args.dry_run})")
    for ev_type, ev in stream_events(args.url):
        if ev_type != "narrate":
            continue
        seq = ev.get("seq", 0)
        spoken = ev.get("spoken", "")
        status = ev.get("status", "")
        print(f"[#{seq} {status}] {spoken}", flush=True)
        if args.dry_run or not spoken:
            continue
        out_wav = os.path.join(args.out_dir, f"noether_ev_{seq:05d}.wav")
        rc = synthesize_with_personaplex(
            spoken=spoken,
            voice_prompt=args.voice_prompt,
            persona=ev.get("persona", args.persona),
            input_wav=args.input_wav,
            out_wav=out_wav,
            cpu_offload=args.cpu_offload,
        )
        if rc != 0:
            print(f"[noether-voice] PersonaPlex exited with code {rc} for event #{seq}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
