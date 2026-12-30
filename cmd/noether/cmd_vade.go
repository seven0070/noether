package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"noether/internal/narrate"
	"noether/internal/vade"
)

func cmdVADE(args []string) int {
	if len(args) == 0 {
		vadeUsage()
		return 2
	}
	sub := args[0]
	rest := args[1:]
	switch sub {
	case "run":
		return cmdVADERun(rest)
	case "evolve":
		return cmdVADEEvolve(rest)
	case "lift":
		return cmdVADELift(rest)
	case "lean-prove":
		return cmdVADELeanProve(rest)
	case "lean-bench":
		return cmdVADELeanBench(rest)
	case "lean-discover":
		return cmdVADELeanDiscover(rest)
	case "lean-export":
		return cmdVADELeanExport(rest)
	case "lean-verify-bundle":
		return cmdVADELeanVerifyBundle(rest)
	case "lean-campaign":
		return cmdVADELeanCampaign(rest)
	case "lean-report":
		return cmdVADELeanReport(rest)
	case "lean-learn":
		return cmdVADELeanLearn(rest)
	case "lean-substrate":
		return cmdVADELeanSubstrate(rest)
	case "lean-search":
		return cmdVADELeanSearch(rest)
	case "lean-compress":
		return cmdVADELeanCompress(rest)
	case "lean-loop":
		return cmdVADELeanLoop(rest)
	case "lean-dist":
		return cmdVADELeanDist(rest)
	case "lean-invent":
		return cmdVADELeanInvent(rest)
	case "lean-pilot":
		return cmdVADELeanPilot(rest)
	case "lean-covering":
		return cmdVADELeanCovering(rest)
	case "grow":
		return cmdVADEGrow(rest)
	case "steer-frontier":
		return cmdVADESteerFrontier(rest)
	case "prime-tower":
		return cmdVADEPrimeTower(rest)
	case "loop-sync":
		return cmdVADELoopSync(rest)
	case "loop-kernel":
		return cmdVADELoopKernel(rest)
	case "loop-frontier":
		return cmdVADELoopFrontier(rest)
	case "time-chamber":
		return cmdVADETimeChamber(rest)
	case "chamber-gateway":
		return cmdVADEChamberGateway(rest)
	case "grand-unify":
		return cmdVADEGrandUnify(rest)
	case "lib-promote":
		return cmdVADELibPromote(rest)
	case "lib-status":
		return cmdVADELibStatus(rest)
	case "lib-rollback":
		return cmdVADELibRollback(rest)
	case "lib-lock":
		return cmdVADELibLock(rest)
	case "radar":
		return cmdVADERadar(rest)
	case "ingest":
		return cmdVADEIngest(rest)
	case "beam-search":
		return cmdVADEBeamSearch(rest)
	case "lib-branch":
		return cmdVADELibBranch(rest)
	case "chamber-ui":
		return cmdVADEChamberUI(rest)
	case "uncovered-demo":
		return cmdVADEUncoveredDemo(rest)
	case "unify-loop":
		return cmdVADEUnifyLoop(rest)
	case "eval-proposer":
		return cmdVADEEvalProposer(rest)
	case "frontier-synth":
		return cmdVADEFrontierSynth(rest)
	case "lib-audit":
		return cmdVADELibAudit(rest)
	case "swarm-run":
		return cmdVADESwarmRun(rest)
	case "identity-keygen":
		return cmdVADEIdentityKeygen(rest)
	case "identity-sign":
		return cmdVADEIdentitySign(rest)
	case "identity-verify":
		return cmdVADEIdentityVerify(rest)
	case "ledger-verify":
		return cmdVADELedgerVerify(rest)
	case "swarm-coord":
		return cmdVADESwarmCoord(rest)
	case "swarm-worker":
		return cmdVADESwarmWorker(rest)
	case "swarm-net":
		return cmdVADESwarmNet(rest)
	case "console-sync":
		return cmdVADEConsoleSync(rest)
	case "premise":
		return cmdVADEPremise(rest)
	case "lean-goal":
		return cmdVADELeanGoal(rest)
	case "inbox":
		return cmdVADEInbox(rest)
	case "organs-sync":
		return cmdVADEOrgansSync(rest)
	case "mathbench-sync":
		return cmdVADEMathBenchSync(rest)
	case "mathbench-session":
		return cmdVADEMathBenchSession(rest)
	case "discover-gate":
		return cmdVADEDiscoverGate(rest)
	case "discover-auto":
		return cmdVADEDiscoverAuto(rest)
	case "discover-frontier":
		return cmdVADEDiscoverFrontier(rest)
	case "audit":
		return cmdVADEAudit(rest)
	case "status":
		return cmdVADEStatus(rest)
	case "sink":
		return cmdVADESink(rest)
	case "flashback":
		return cmdVADEFlashback(rest)
	case "help", "-h", "--help":
		vadeUsage()
		return 0
	default:
		fmt.Fprintf(os.Stderr, "unknown vade subcommand %q\n", sub)
		vadeUsage()
		return 2
	}
}

func vadeUsage() {
	fmt.Fprintln(os.Stderr, "usage: noether vade <run|evolve|lift|lean-prove|lean-bench|lean-discover|lean-export|lean-verify-bundle|lean-campaign|lean-report|lean-learn|lean-substrate|lean-search|lean-compress|lean-loop|lean-dist|lean-invent|lean-pilot|lean-covering|grow|steer-frontier|prime-tower|loop-sync|loop-kernel|loop-frontier|time-chamber|chamber-gateway|grand-unify|lib-promote|lib-status|lib-rollback|lib-lock|radar|ingest|beam-search|lib-branch|chamber-ui|uncovered-demo|unify-loop|eval-proposer|frontier-synth|lib-audit|swarm-run|identity-keygen|identity-sign|identity-verify|ledger-verify|swarm-coord|swarm-worker|swarm-net|console-sync|premise|lean-goal|inbox|organs-sync|mathbench-sync|mathbench-session|discover-gate|discover-auto|discover-frontier|audit|status|sink|flashback> [flags]")
	fmt.Fprintln(os.Stderr, "subcommands:")
	fmt.Fprintln(os.Stderr, "  run                --campaign=<spec.json> --out=<dir> [--narrate] [--speak] [--persona=simple|referee|researcher] [--json]")
	fmt.Fprintln(os.Stderr, "  evolve             --spec=<evolve.json> --out=<dir> [--narrate] [--speak] [--persona=simple|referee|researcher] [--json]")
	fmt.Fprintln(os.Stderr, "  lift               --name=<id> --a=1 --b=1 --colors=3 [--distinct=true|false] --slope=M --intercept=B --min-shift=C0 --out=<dir> [--backend=auto] [--use-lrat] [--lean-check] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-prove         (--conjectures=<file.json> | --name=<id> --statement=<prop>) [--domain=<d>] [--library=<lemmas.jsonl>] [--strategy-memory=<strat.jsonl>] [--out=<dir>] [--proposer=offline|http] [--api-base=<url>] [--api-key-env=<ENV>] [--model=<id>] [--escalate-model=<id>] [--max-attempts=4] [--timeout=45] [--counterexample-first=true] [--decompose=true] [--max-sublemmas=3] [--max-context-lemmas=16] [--prelude=false] [--tree-search=false] [--workers=1] [--lean-bin=<path>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-bench         [--suite=frontier|frontier30|apex40|compose30|universal40|analysis40|olympiad30|master50|int|all] [--file=<bench.json|jsonl>] [--baseline=<prev.json>] [--fail-on-regression=false] [--passes=1] [--proposer=offline|http] [--api-base=<url>] [--api-key-env=<ENV>] [--model=<id>] [--escalate-model=<id>] [--workers=2] [--max-attempts=4] [--decompose=true] [--max-sublemmas=3] [--max-context-lemmas=16] [--prelude=false] [--tree-search=false] [--library=<lemmas.jsonl>] [--strategy-memory=<strat.jsonl>] [--out=<dir>] [--lean-bin=<path>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-discover      [--domain=mixed|number_theory|algebra|int|divisibility|primes|sums|combinatorics|recurrences|graph_theory|pell_diophantine|prime_field|extremal_graphs|composed_theorems] [--rounds=3] [--per-round=4] [--proposer=offline|http] [--api-base=<url>] [--api-key-env=<ENV>] [--model=<id>] [--escalate-model=<id>] [--workers=2] [--max-attempts=4] [--decompose=true] [--tree-search=false] [--prelude=true] [--library=<lemmas.jsonl>] [--strategy-memory=<strat.jsonl>] [--out=<dir>] [--lean-bin=<path>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-export        [--library=<lemmas.jsonl>] [--prelude=true] [--bundle=false] --out=<Theory.lean> [--lean-bin=<path>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-verify-bundle --manifest=<Theory.lean.bundle.json> [--lean-bin=<path>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-campaign      --workspace=<dir> [--domains=number_theory,int,divisibility,algebra] [--per-domain=3] [--proposer=offline|http] [--model=<id>] [--escalate-model=<id>] [--workers=2] [--prelude=true] [--seal-bundle=true] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-report        --workspace=<dir> [--out=<REPORT.md>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-learn         [--list-open] [--target=collatz|goldbach|legendre|twin_primes|odd_perfect|brocard|erdos_straus|beal|bunyakovsky_sq1|sophie_germain|mersenne_primes|fermat_composites|all] [--rounds=3] [--max-mod-bits=8] [--out=discoveries/frontier_learn] [--lean-bin=lean] [--workers=4] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-substrate     [--lean-bin=lean] [--lake-dir=<dir>] [--verify-smoke] [--manifest-out=<file.json>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-search        --name=<id> --stmt=<prop> [--domain=<d>] [--proposer=offline|http] [--workers=4] [--max-nodes=24] [--max-calls=32] [--out=discoveries/lean_search] [--resume] [--lake-dir=<dir>] [--export-rlvr=<file.jsonl>] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-compress      (--demo-heldout | --trajectories=<trajectories.jsonl>) [--out=discoveries/lean_compress] [--min-utility=0.0] [--max-promoted=8] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-loop          [--demo-eval] [--generations=3] [--workers=4] [--max-calls=2] [--max-nodes=6] [--seed=42] [--out=discoveries/lean_loop] [--lean-bin=lean] [--lake-dir=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-dist          [--demo-cluster] [--workers=4] [--lease-ms=15000] [--max-retries=3] [--max-calls=6] [--max-nodes=12] [--seed=42] [--simulate-faults] [--blood-url=<url>] [--blood-room=<id>] [--blood-key=<key>] [--out=discoveries/lean_dist] [--lean-bin=lean] [--lake-dir=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-invent        [--demo-invent] [--min-novelty=0.25] [--min-utility=0.5] [--max-promoted=4] [--max-calls=2] [--seed=42] [--out=discoveries/lean_invent] [--lean-bin=lean] [--lake-dir=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-pilot         [--demo-pilot] [--workers=4] [--generations=2] [--max-calls=2] [--max-nodes=8] [--lease-ms=15000] [--max-retries=3] [--seed=42] [--simulate-faults] [--blood-url=<url>] [--blood-room=<id>] [--blood-key=<key>] [--out=discoveries/lean_pilot] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-covering      [--target=all|erdos_straus|collatz] [--es-modulus=840] [--collatz-bits=10] [--verify-lean=true] [--out=discoveries/lean_covering] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  grow               [--demo-noether] [--action=scan|attach|observe|tick|run|plan|evaluate|status|stop|resume|graft|detach|dashboard|snapshot|rollback|fork|merge|teach] [--subject=.] [--state=<state.json>] [--out=discoveries/grow_noether] [--steer=k:v,...] [--task=<id>] [--score=0.5] [--tags=a,b] [--cycles=5] [--command=<cmd>] [--timeout=60] [--discard-grown] [--dashboard-out=<file.html>] [--label=snap] [--snapshot=<snap.json>] [--child-state=<file.json>] [--other-state=<file.json>] [--mutation=0.05] [--seed=42] [--json]")
	fmt.Fprintln(os.Stderr, "  steer-frontier     [--subject=.] [--collatz-bits=13] [--verify-lean=true] [--out=discoveries/lean_steer] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  prime-tower        [--subject=.] [--primes=11,19,23,31,47,59,71,79] [--collatz-bits=15] [--verify-lean=true] [--out=discoveries/lean_tower] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  loop-sync          [--subject=.] [--in=<bundle-dir>] [--out=discoveries/noether_loop] [--generations=2] [--lean-bin=lean] [--lake-dir=substrate] [--timeout=60] [--json]")
	fmt.Fprintln(os.Stderr, "  loop-kernel        [--addr=127.0.0.1:8766] [--origin=https://noether-loop.apps.grok.bot] [--token=<secret>] [--token-env=NOETHER_LOOP_TOKEN] [--allow-non-loopback=false] [--lean-bin=lean] [--lake-dir=substrate] [--timeout=30]")
	fmt.Fprintln(os.Stderr, "  loop-frontier      [--subject=.] [--primes=11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,167,179,191,223,239] [--collatz-bits=16] [--verify-lean=true] [--out=discoveries/loop_frontier] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  time-chamber       [--subject=.] [--snapshot-in=<file.json>] [--snapshot-out=<file.json>] [--out=discoveries/time_chamber] [--domain=\"Whole Mathematics\"] [--time-dilation=365] [--inside-days=30] [--seed=2026] [--verify-lean=true] [--shadow=false] [--lean-bin=lean] [--lake-dir=substrate] [--timeout=90] [--json]")
	fmt.Fprintln(os.Stderr, "  chamber-gateway    [--run-phase4-demo] [--addr=127.0.0.1:8767] [--origin=https://noether-time-chamber.apps.grok.bot] [--token=<secret>] [--token-env=NOETHER_CHAMBER_TOKEN] [--allow-non-loopback=false] [--subject=.] [--snapshot-in=<file.json>] [--out=discoveries/chamber_gateway] [--lean-bin=lean] [--lake-dir=substrate] [--timeout=90] [--json]")
	fmt.Fprintln(os.Stderr, "  grand-unify        [--subject=.] [--out=discoveries/grand_unify] [--home=<dir>] [--verify-lean=true] [--lean-bin=lean] [--lake-dir=substrate] [--timeout=120] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-promote        --module=<Name> (--file=<Mod.lean> | --source=<lean>) [--home=<dir>] [--receipt=<ref>] [--domain=number_theory] [--lean-bin=lean] [--lake-dir=substrate] [--require-approval=false] [--human-approved=false] [--timeout=90] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-status         [--home=<dir>] [--verify=true] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-rollback       --to=<library-hash> [--home=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-lock           [--home=<dir>] [--out=library.lock.json] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  radar              [--home=<dir>] [--run-compound-demo=false] [--out=discoveries/radar] [--lean-bin=lean] [--lake-dir=substrate] [--otlp-endpoint=<url>] [--seed=42] [--timeout=90] [--json]")
	fmt.Fprintln(os.Stderr, "  ingest             --url=<allowlisted-url> --kind=arxiv|mathoverflow|zulip|github|web [--home=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  beam-search        [--frontier] [--gate=poly|lean] [--goals=chain1,chain2,chain3,chain4] [--beam-width=3] [--home=<dir>] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-branch         [--action=init|verify|gc-plan|gc-apply|lock] [--keep-last=3] [--home=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  chamber-ui         [--addr=127.0.0.1:8765] [--home=<dir>]")
	fmt.Fprintln(os.Stderr, "  uncovered-demo     [--home=<dir>] [--out=discoveries/uncovered] [--use-lean=true] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  unify-loop         [--home=<dir>] [--out=discoveries/unify_loop] [--use-lean=true] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  eval-proposer      [--mode=replay|live|record] [--cassette=<file.json>] [--max-rounds=3] [--max-requests=16] [--max-tokens=32000] [--max-cost-usd=0.50] [--home=<dir>] [--out=discoveries/eval_proposer] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  frontier-synth     [--es-min-prime=137] [--es-count=2] [--type2-primes=csv] [--collatz-max-k=5] [--sieve-count=0] [--verify-lean=true] [--home=<dir>] [--out=discoveries/frontier_synth] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  lib-audit          (--export=<bundle.tar.gz|dir> | --bundle=<path> | --lock=<library.lock.json>) [--verify-lean=true] [--home=<dir>] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  swarm-run          [--workers=2] [--es-min-prime=137] [--es-count=2] [--collatz-max-k=4] [--verify-lean=true] [--export-bundle=<path>] [--home=<dir>] [--out=discoveries/swarm_run] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  identity-keygen    [--home=<dir>] [--label=<name>] [--out=<ed25519.json>] [--json]")
	fmt.Fprintln(os.Stderr, "  identity-sign      --kind=human_gate_promotion|audit_bundle|worker_result --payload=<text> [--subject=<hash>] [--approver=<name>] [--verifier=<id>] [--worker=<id>] [--home=<dir>] [--key=<ed25519.json>] [--json]")
	fmt.Fprintln(os.Stderr, "  identity-verify    --attestation=<file.json> [--json]")
	fmt.Fprintln(os.Stderr, "  ledger-verify      [--home=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  swarm-coord        [--addr=127.0.0.1:8770] [--home=<dir>] [--queue=<path>] [--lease-ms=15000] [--jobs=<file.json>] [--verify-lean=false] [--json]")
	fmt.Fprintln(os.Stderr, "  swarm-worker       --coord=<url> --id=<worker-id> [--home=<dir>] [--key=<ed25519.json>] [--verify-lean=false] [--die-after-lease=false]")
	fmt.Fprintln(os.Stderr, "  swarm-net          [--workers=3] [--lease-ms=400] [--die-worker=worker-00] [--home=<dir>] [--verify-lean=false] [--json]")
	fmt.Fprintln(os.Stderr, "  console-sync       [--url=https://noether-console.apps.grok.bot] [--fixture=<file.json>] [--offline=false] [--max-concepts=8] [--verify-lean=true] [--export-bundle=<path>] [--home=<dir>] [--out=discoveries/console_sync] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  premise            (--q=<query> | --dump=<path.jsonl>) [--limit=10] [--home=<dir>] [--lake-dir=substrate] [--console-url=<url>] [--json]")
	fmt.Fprintln(os.Stderr, "  lean-goal          --stmt=<prop> (--tactic=<tac> | --tactics=<t1;t2>) [--imports=<csv>] [--home=<dir>] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  inbox              [--action=list|sync] [--home=<dir>] [--json]")
	fmt.Fprintln(os.Stderr, "  organs-sync        [--url=https://noether-organs.apps.grok.bot] [--offline=false] [--verify-lean=true] [--dump-premises=<path.jsonl>] [--home=<dir>] [--out=discoveries/organs_sync] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  mathbench-sync     [--url=https://mathbench.apps.grok.bot] [--tag='unit fractions'] [--open=true] [--limit=25] [--offline=false] [--verify-lean=true] [--agent=noether] [--home=<dir>] [--out=discoveries/mathbench_sync] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  mathbench-session  --action=start|tactic|backtrack|finish|automate|leaderboard [--session=<id>] [--stmt=<prop>] [--tactic=<tac>] [--imports=<csv>] [--agent=noether] [--home=<dir>] [--lake-dir=substrate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  discover-gate      (--problem=<spec.json> | --demo-adversarial | --replay=<run-id>) [--store=<dir>] [--out=discoveries/discover_gate] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  discover-auto      [--config=<autonomous-config.json>] [--seed=42] [--max-runs=16] [--max-wall=120] [--stop-file=<path>] [--out=discoveries/discover_auto] [--lean-bin=lean] [--json]")
	fmt.Fprintln(os.Stderr, "  discover-frontier  [--seed=42] [--max-runs=12] [--max-wall=120] [--stop-file=<path>] [--verify-lean=true] [--out=discoveries/discover_frontier] [--lean-bin=lean] [--lake-dir=substrate] [--json]")
	fmt.Fprintln(os.Stderr, "  audit      --ledger=<path/ledger.jsonl> [--check-drat=true] [--cross-check=false] [--check-lean=false] [--narrate] [--speak] [--persona=simple|referee|researcher] [--json]")
	fmt.Fprintln(os.Stderr, "  status     --ledger=<path/ledger.jsonl> [--json]")
	fmt.Fprintln(os.Stderr, "  sink       --workspace=<dir> [--max-cx=32] [--json]")
	fmt.Fprintln(os.Stderr, "  flashback  <save|list|restore> --workspace=<dir> [--label=<text>] [--id=<snapshot-id>] [--json]")
}

func cmdVADERun(args []string) int {
	fs := flag.NewFlagSet("vade run", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	campaignPath := fs.String("campaign", "", "path to campaign JSON specification")
	outDir := fs.String("out", "", "output directory for ledger, memory, and verified artifacts")
	narrateFlag := fs.Bool("narrate", false, "emit one-way spoken narration lines for verified discoveries")
	speakFlag := fs.Bool("speak", false, "speak narration aloud via local OS TTS if available")
	personaRaw := fs.String("persona", "simple", "narration persona (simple|referee|researcher)")
	asJSON := fs.Bool("json", false, "output structured JSON summary")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *campaignPath == "" || *outDir == "" {
		fmt.Fprintln(os.Stderr, "error: --campaign and --out are required")
		vadeUsage()
		return 2
	}
	persona, perr := narrate.ParsePersona(*personaRaw)
	if perr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", perr)
		return 2
	}
	data, err := os.ReadFile(*campaignPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading campaign %q: %v\n", *campaignPath, err)
		return 1
	}
	var spec vade.CampaignSpec
	if err := json.Unmarshal(data, &spec); err != nil {
		fmt.Fprintf(os.Stderr, "error parsing campaign %q: %v\n", *campaignPath, err)
		return 1
	}
	logOut := os.Stdout
	if *asJSON {
		logOut = os.Stderr
	}
	summary, err := vade.RunCampaign(context.Background(), spec, *outDir, logOut)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade run failed: %v\n", err)
		return 1
	}
	if *narrateFlag || *speakFlag {
		for _, th := range summary.InfiniteTheorems {
			if th.LeanVerified {
				ev := narrate.Render(persona, "infinite_theorem", "PROVED", th.Formula, "", map[string]any{
					"formula": th.Formula, "min_shift": th.MinShift, "engine": th.ProofEngine, "literature_status": "candidate-novel-unconfirmed",
				})
				fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
				if *speakFlag {
					narrate.SpeakLocal(ev.Spoken)
				}
			}
		}
		for _, ao := range summary.AlgebraOutcomes {
			ev := narrate.Render(persona, "algebra_cert", ao.EpistemicStatus, ao.Name, ao.Detail, map[string]any{"goal": ao.Goal})
			fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
			if *speakFlag {
				narrate.SpeakLocal(ev.Spoken)
			}
		}
	}
	if *asJSON {
		b, _ := json.MarshalIndent(summary, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("DONE: campaign=%s exact=%d bounded=%d refuted=%d mined=%d infinite_theorems=%d algebra=%d (%dms)\n",
			summary.CampaignName, summary.ExactFound, summary.BoundedFound, summary.ConjecturesRefuted,
			len(summary.ConjecturesMined), len(summary.InfiniteTheorems), summary.AlgebraChecked, summary.ElapsedMs)
	}
	return 0
}

func cmdVADELift(args []string) int {
	fs := flag.NewFlagSet("vade lift", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	name := fs.String("name", "vade_family", "family identifier")
	a := fs.Int("a", 1, "coefficient a in a*x + b*y + k*c = z")
	b := fs.Int("b", 1, "coefficient b in a*x + b*y + k*c = z")
	shiftStep := fs.Int("shift-step", 1, "multiplier k in a*x + b*y + k*c = z")
	colors := fs.Int("colors", 3, "number of colors")
	distinct := fs.Bool("distinct", true, "require pairwise-distinct variables")
	slope := fs.Int("slope", 13, "M in M*c + B")
	intercept := fs.Int("intercept", 22, "B in M*c + B")
	minShift := fs.Int("min-shift", 1, "minimum shift c0 for ∀ c >= c0")
	litNote := fs.String("literature-note", "", "honest literature attribution note")
	outDir := fs.String("out", "", "output directory for generated .lean and core certificates")
	backend := fs.String("backend", "auto", "external SAT backend (auto|kissat|cadical)")
	useLRAT := fs.Bool("use-lrat", false, "force CPS LRAT-to-Lean4 compiler even for small cores")
	leanCheck := fs.Bool("lean-check", true, "verify generated theorem in Lean 4 pure kernel")
	timeoutSec := fs.Int("timeout", 60, "SAT timeout in seconds")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *outDir == "" {
		fmt.Fprintln(os.Stderr, "error: --out is required")
		return 2
	}
	res, err := vade.LiftToLean4(context.Background(), vade.LiftSpec{
		Family: vade.FamilySpec{
			Name:           *name,
			Colors:         *colors,
			A:              *a,
			B:              *b,
			D:              1,
			ShiftStep:      *shiftStep,
			Distinct:       *distinct,
			LiteratureNote: *litNote,
		},
		Slope:       *slope,
		Intercept:   *intercept,
		MinShift:    *minShift,
		TheoremName: *name,
		Namespace:   "NoetherVADE",
		OutDir:      *outDir,
		Backend:     *backend,
		UseLRAT:     *useLRAT,
		LeanCheck:   *leanCheck,
		TimeoutSec:  *timeoutSec,
	})
	if *asJSON {
		out, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(out))
	} else if err == nil {
		if res.ProofEngine == "cps_lrat" {
			fmt.Printf("LIFTED: ∀ c >= %d, R = %s | engine=cps_lrat | core=%d pts / %d triples | lrat_lemmas=%d | lean=%v | %s\n",
				res.MinShift, res.Formula, res.CorePoints, res.CoreTriples, res.LRATLemmas, res.LeanVerified, res.LeanPath)
		} else {
			fmt.Printf("LIFTED: ∀ c >= %d, R = %s | engine=%s | core=%d pts / %d triples | leaves=%d splits=%d subs=%d | lean=%v | %s\n",
				res.MinShift, res.Formula, res.ProofEngine, res.CorePoints, res.CoreTriples, res.ProofLeaves, res.ProofSplits, res.SubTheorems, res.LeanVerified, res.LeanPath)
		}
		if res.LeanAxioms != "" {
			fmt.Println(res.LeanAxioms)
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade lift failed: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEAudit(args []string) int {
	fs := flag.NewFlagSet("vade audit", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	ledgerPath := fs.String("ledger", "", "path to ledger.jsonl")
	checkDRAT := fs.Bool("check-drat", true, "re-verify every stored DRAT proof with internal/drat")
	crossCheck := fs.Bool("cross-check", false, "also cross-check DRAT proofs with drat-trim")
	checkLean := fs.Bool("check-lean", false, "re-verify stored Lean 4 proofs in pure kernel")
	narrateFlag := fs.Bool("narrate", false, "emit one-way spoken narration summary of audit")
	speakFlag := fs.Bool("speak", false, "speak audit result aloud via local OS TTS if available")
	personaRaw := fs.String("persona", "simple", "narration persona (simple|referee|researcher)")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *ledgerPath == "" {
		fmt.Fprintln(os.Stderr, "error: --ledger is required")
		return 2
	}
	persona, perr := narrate.ParsePersona(*personaRaw)
	if perr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", perr)
		return 2
	}
	rep, err := vade.AuditLedger(*ledgerPath, vade.AuditOptions{
		BaseDir:    filepath.Dir(*ledgerPath),
		CheckDRAT:  *checkDRAT,
		CrossCheck: *crossCheck,
		CheckLean:  *checkLean,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade audit error: %v\n", err)
		return 1
	}
	detail := fmt.Sprintf("entries=%d artifacts=%d drat=%d certs=%d lean=%d errors=%d",
		rep.EntriesChecked, rep.ArtifactsChecked, rep.DRATChecked, rep.CertsChecked, rep.LeanChecked, len(rep.Errors))
	if *narrateFlag || *speakFlag {
		st := "OK"
		if !rep.Valid {
			st = "ERROR"
		}
		ev := narrate.Render(persona, "ledger_audit", st, "Ledger Audit", detail, nil)
		if !*asJSON {
			fmt.Printf("[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
		}
		if *speakFlag {
			narrate.SpeakLocal(ev.Spoken)
		}
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		status := "VALID"
		if !rep.Valid {
			status = "INVALID"
		}
		fmt.Printf("%s ledger %s (entries=%d hash_chain=%v artifacts=%d drat=%d certs=%d lean=%d errors=%d)\n",
			status, rep.LedgerPath, rep.EntriesChecked, rep.HashChainOK, rep.ArtifactsChecked, rep.DRATChecked, rep.CertsChecked, rep.LeanChecked, len(rep.Errors))
		for _, e := range rep.Errors {
			fmt.Fprintf(os.Stderr, "  - %s\n", e)
		}
	}
	if !rep.Valid {
		return 1
	}
	return 0
}

func cmdVADEStatus(args []string) int {
	fs := flag.NewFlagSet("vade status", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	ledgerPath := fs.String("ledger", "", "path to ledger.jsonl")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *ledgerPath == "" {
		fmt.Fprintln(os.Stderr, "error: --ledger is required")
		return 2
	}
	entries, err := vade.LoadLedger(*ledgerPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade status error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(entries, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("VADE Ledger: %s (%d entries)\n", *ledgerPath, len(entries))
	for _, e := range entries {
		switch e.Kind {
		case "exact_value":
			fmt.Printf("  #%02d [%-8s] %-24s shift=%-3d exact=%-4d (solver=%s TCB=%v cross=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Shift, e.ExactValue, e.Solver, e.VerifiedByTCB, e.CrossCheckOK)
		case "infinite_theorem":
			fmt.Printf("  #%02d [%-8s] %-24s INFINITE: ∀ c >= %d, R = %s (lean=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.MinShift, e.Formula, e.LeanVerified)
		case "conjecture_refuted":
			fmt.Printf("  #%02d [%-8s] %-24s REFUTED %s (shift=%d actual=%d)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.Shift, e.ExactValue)
		case "algebra_cert":
			fmt.Printf("  #%02d [%-8s] %-24s ALGEBRA: %s (TCB=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.VerifiedByTCB)
		default:
			fmt.Printf("  #%02d [%-8s] %-24s %s: %s\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Kind, e.Detail)
		}
	}
	return 0
}

func cmdVADESink(args []string) int {
	fs := flag.NewFlagSet("vade sink", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	workspace := fs.String("workspace", "", "VADE workspace directory containing ledger.jsonl / memory.json")
	maxCX := fs.Int("max-cx", 32, "maximum counterexamples to pin")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *workspace == "" {
		fmt.Fprintln(os.Stderr, "error: --workspace is required")
		return 2
	}
	sink, err := vade.BuildTruthSink(*workspace, *maxCX)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade sink error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(sink, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Print(sink.PromptBlock)
	}
	return 0
}

func cmdVADEFlashback(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether vade flashback <save|list|restore> --workspace=<dir> [--label=<text>] [--id=<id>] [--json]")
		return 2
	}
	action := args[0]
	fs := flag.NewFlagSet("vade flashback", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	workspace := fs.String("workspace", "", "VADE workspace directory")
	label := fs.String("label", "checkpoint", "label for save")
	id := fs.String("id", "", "flashback ID for restore")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args[1:]); err != nil {
		return 2
	}
	if *workspace == "" {
		fmt.Fprintln(os.Stderr, "error: --workspace is required")
		return 2
	}
	switch action {
	case "save":
		meta, err := vade.SaveFlashback(*workspace, *label)
		if err != nil {
			fmt.Fprintf(os.Stderr, "flashback save error: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(meta, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("SAVED flashback %s (label=%q entries=%d counterexamples=%d)\n", meta.ID, meta.Label, meta.LedgerEntries, meta.Counterexamples)
		}
		return 0
	case "list":
		list, err := vade.ListFlashbacks(*workspace)
		if err != nil {
			fmt.Fprintf(os.Stderr, "flashback list error: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(list, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("Flashbacks in %s (%d):\n", *workspace, len(list))
			for _, m := range list {
				fmt.Printf("  %s  label=%-20s entries=%-3d cx=%d\n", m.ID, m.Label, m.LedgerEntries, m.Counterexamples)
			}
		}
		return 0
	case "restore":
		if *id == "" {
			fmt.Fprintln(os.Stderr, "error: --id is required for restore")
			return 2
		}
		meta, err := vade.RestoreFlashback(*workspace, *id)
		if err != nil {
			fmt.Fprintf(os.Stderr, "flashback restore error: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(meta, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("RESTORED flashback %s (label=%q entries=%d counterexamples=%d)\n", meta.ID, meta.Label, meta.LedgerEntries, meta.Counterexamples)
		}
		return 0
	default:
		fmt.Fprintf(os.Stderr, "unknown flashback action %q (want save|list|restore)\n", action)
		return 2
	}
}

func cmdVADEEvolve(args []string) int {
	fs := flag.NewFlagSet("vade evolve", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	specPath := fs.String("spec", "", "path to Proof-Life EvolveSpec JSON file")
	outDir := fs.String("out", "", "output directory for ledger, memory, genomes, and verified Lean/DRAT proofs")
	narrateFlag := fs.Bool("narrate", false, "emit one-way spoken narration lines for discoveries")
	speakFlag := fs.Bool("speak", false, "speak narration aloud via local OS TTS if available")
	personaRaw := fs.String("persona", "simple", "narration persona (simple|referee|researcher)")
	asJSON := fs.Bool("json", false, "output structured JSON summary")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *specPath == "" || *outDir == "" {
		fmt.Fprintln(os.Stderr, "error: --spec and --out are required")
		vadeUsage()
		return 2
	}
	persona, perr := narrate.ParsePersona(*personaRaw)
	if perr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", perr)
		return 2
	}
	data, err := os.ReadFile(*specPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading evolve spec %q: %v\n", *specPath, err)
		return 1
	}
	var spec vade.EvolveSpec
	if err := json.Unmarshal(data, &spec); err != nil {
		fmt.Fprintf(os.Stderr, "error parsing evolve spec %q: %v\n", *specPath, err)
		return 1
	}
	logOut := os.Stdout
	if *asJSON {
		logOut = os.Stderr
	}
	sum, err := vade.RunEvolution(context.Background(), spec, *outDir, logOut)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade evolve failed: %v\n", err)
		return 1
	}
	if *narrateFlag || *speakFlag {
		for _, th := range sum.InfiniteTheorems {
			if th.LeanVerified {
				ev := narrate.Render(persona, "infinite_theorem", "PROVED", th.Formula, "", map[string]any{
					"formula": th.Formula, "min_shift": th.MinShift, "engine": th.ProofEngine, "literature_status": "candidate-novel-unconfirmed",
				})
				fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
				if *speakFlag {
					narrate.SpeakLocal(ev.Spoken)
				}
			}
		}
	}
	if *asJSON {
		b, _ := json.MarshalIndent(sum, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("EVOLVE DONE: campaign=%s ticks=%d organisms=%d (proved=%d extinct=%d) infinite_theorems=%d energy_spent=%dms reserve=%dms (%dms)\n",
			sum.CampaignName, sum.Ticks, sum.TotalOrganisms, sum.ProvedOrganisms, sum.ExtinctOrganisms,
			len(sum.InfiniteTheorems), sum.TotalSpentMs, sum.ReserveEnergyMs, sum.ElapsedMs)
	}
	return 0
}

type leanProveSummary struct {
	Proved      int                     `json:"proved"`
	Refuted     int                     `json:"refuted"`
	Total       int                     `json:"total"`
	LibrarySize int                     `json:"library_size"`
	LibraryPath string                  `json:"library_path,omitempty"`
	Escalation  *vade.EscalationStats   `json:"escalation,omitempty"`
	Outcomes    []vade.LeanProofOutcome `json:"outcomes"`
}

func resolveLeanBin(explicit string) (string, error) {
	if explicit != "" {
		if _, err := os.Stat(explicit); err != nil {
			return "", fmt.Errorf("lean binary %q not accessible: %w", explicit, err)
		}
		return explicit, nil
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p, nil
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand, nil
		}
	}
	return "", errors.New("lean binary not found on PATH or $HOME/.elan/bin/lean")
}

func cmdVADELeanProve(args []string) int {
	defaultBase := "https://api.arena.ai/v1"
	if envBase := strings.TrimSpace(os.Getenv("NOETHER_LLM_BASE_URL")); envBase != "" {
		defaultBase = envBase
	}

	fs := flag.NewFlagSet("vade lean-prove", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	conjecturesPath := fs.String("conjectures", "", "path to JSON array of Lean conjectures")
	name := fs.String("name", "", "theorem identifier (single-conjecture mode)")
	statement := fs.String("statement", "", "single-line Lean 4 proposition (single-conjecture mode)")
	domain := fs.String("domain", "", "optional domain tag (single-conjecture mode)")
	libraryPath := fs.String("library", "", "optional JSONL lemma library path (loaded if present, saved after run)")
	outDir := fs.String("out", ".noether-lean-out", "directory for generated .lean proof files")
	proposerKind := fs.String("proposer", "offline", "proposer backend: offline|http")
	apiBase := fs.String("api-base", defaultBase, "OpenAI-compatible base URL (for --proposer=http)")
	apiKeyEnv := fs.String("api-key-env", "ARENA_API_KEY", "environment variable holding API key (for --proposer=http)")
	model := fs.String("model", "claude-sonnet-5-6", "model identifier (for --proposer=http)")
	escalateModel := fs.String("escalate-model", "", "optional stronger model to escalate to after primary attempts fail (e.g. claude-opus-5-6)")
	maxAttempts := fs.Int("max-attempts", 4, "default max repair attempts per conjecture")
	timeoutSec := fs.Int("timeout", 45, "HTTP request timeout in seconds (for --proposer=http)")
	counterexampleFirst := fs.Bool("counterexample-first", true, "hunt small Nat counterexamples and verify refutations in Lean 4 before invoking proposer")
	decompose := fs.Bool("decompose", true, "automatically split hard conjectures into smaller helper lemmas when direct proving fails")
	treeSearch := fs.Bool("tree-search", false, "enable branching proof-tree search with backtracking across distinct strategy angles")
	maxSubLemmas := fs.Int("max-sublemmas", 3, "maximum helper sub-lemmas to attempt when decomposing (1..5)")
	maxContextLemmas := fs.Int("max-context-lemmas", 16, "max relevant prior lemmas included in each Lean preamble (0=all)")
	strategyMemoryPath := fs.String("strategy-memory", "", "optional JSONL strategy memory path (loaded if present, saved after run)")
	workers := fs.Int("workers", 1, "parallel worker count (1=sequential compounding, 2..8=parallel batch)")
	prelude := fs.Bool("prelude", false, "preload Noether's 17 verified zero-Mathlib foundational Nat lemmas into the library")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean)")
	asJSON := fs.Bool("json", false, "output structured JSON summary")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *maxAttempts <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-attempts must be > 0")
		return 2
	}
	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}
	if *maxSubLemmas <= 0 || *maxSubLemmas > 5 {
		fmt.Fprintln(os.Stderr, "error: --max-sublemmas must be between 1 and 5")
		return 2
	}
	if *maxContextLemmas < 0 {
		fmt.Fprintln(os.Stderr, "error: --max-context-lemmas must be >= 0")
		return 2
	}
	if *workers < 1 || *workers > 8 {
		fmt.Fprintln(os.Stderr, "error: --workers must be between 1 and 8")
		return 2
	}

	var conjectures []vade.LeanConjecture
	if *conjecturesPath != "" {
		data, err := os.ReadFile(*conjecturesPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading conjectures %q: %v\n", *conjecturesPath, err)
			return 2
		}
		if err := json.Unmarshal(data, &conjectures); err != nil {
			fmt.Fprintf(os.Stderr, "error parsing conjectures %q: %v\n", *conjecturesPath, err)
			return 2
		}
		if len(conjectures) == 0 {
			fmt.Fprintln(os.Stderr, "error: conjectures file contains no entries")
			return 2
		}
	} else {
		if strings.TrimSpace(*name) == "" || strings.TrimSpace(*statement) == "" {
			fmt.Fprintln(os.Stderr, "error: provide either --conjectures=<file.json> or both --name and --statement")
			vadeUsage()
			return 2
		}
		conjectures = []vade.LeanConjecture{{
			Name:        *name,
			Statement:   *statement,
			Domain:      *domain,
			MaxAttempts: *maxAttempts,
		}}
	}

	for i := range conjectures {
		if conjectures[i].MaxAttempts <= 0 {
			conjectures[i].MaxAttempts = *maxAttempts
		}
		if !*counterexampleFirst {
			conjectures[i].SkipCounterexample = true
		}
		if conjectures[i].MaxContextLemmas == 0 && *maxContextLemmas > 0 {
			conjectures[i].MaxContextLemmas = *maxContextLemmas
		}
	}

	var stratMem *vade.StrategyMemory
	if *strategyMemoryPath != "" {
		stratMem = vade.NewStrategyMemory()
		if _, statErr := os.Stat(*strategyMemoryPath); statErr == nil {
			if err := stratMem.LoadJSONL(*strategyMemoryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading strategy memory %q: %v\n", *strategyMemoryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating strategy memory %q: %v\n", *strategyMemoryPath, statErr)
			return 2
		}
	}

	var proposer vade.LeanProposer
	var decomposer vade.LeanDecomposer
	var escProposer *vade.EscalatingProposer
	switch strings.ToLower(strings.TrimSpace(*proposerKind)) {
	case "offline":
		proposer = vade.OfflineTacticProposer{}
		if *decompose {
			decomposer = vade.OfflinePatternDecomposer{}
		}
		if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(proposer, stratMem)
		}
	case "http":
		apiKey := os.Getenv(*apiKeyEnv)
		if apiKey == "" {
			fmt.Fprintf(os.Stderr, "error: environment variable %s is unset or empty for --proposer=http\n", *apiKeyEnv)
			return 2
		}
		primary := &vade.HTTPChatLeanProposer{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		if strings.TrimSpace(*escalateModel) != "" {
			escalated := &vade.HTTPChatLeanProposer{
				BaseURL: *apiBase,
				Model:   strings.TrimSpace(*escalateModel),
				APIKey:  apiKey,
				Timeout: time.Duration(*timeoutSec) * time.Second,
			}
			escProposer = vade.NewEscalatingProposer(stratMem, primary, escalated, 2)
			proposer = escProposer
		} else if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(primary, stratMem)
		} else {
			proposer = primary
		}
		if *decompose {
			decomposer = &vade.HTTPChatLeanDecomposer{
				BaseURL:      *apiBase,
				Model:        *model,
				APIKey:       apiKey,
				Timeout:      time.Duration(*timeoutSec) * time.Second,
				MaxSubLemmas: *maxSubLemmas,
			}
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --proposer %q (expected offline|http)\n", *proposerKind)
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	lib := vade.NewLemmaLibrary()
	if *libraryPath != "" {
		if _, statErr := os.Stat(*libraryPath); statErr == nil {
			if err := lib.LoadJSONL(*libraryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading library %q: %v\n", *libraryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating library %q: %v\n", *libraryPath, statErr)
			return 2
		}
	}
	if *prelude {
		vade.LoadPreludeInto(lib)
	}

	sum := leanProveSummary{
		Total:       len(conjectures),
		LibraryPath: *libraryPath,
		Outcomes:    make([]vade.LeanProofOutcome, 0, len(conjectures)),
	}

	ctx := context.Background()
	outcomes, err := vade.RunProofBatch(ctx, conjectures, lib, proposer, decomposer, vade.BatchConfig{
		Workers:          *workers,
		LeanBin:          leanBin,
		OutDir:           *outDir,
		Decompose:        *decompose,
		DecomposeOpts:    vade.DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: *maxSubLemmas, SubAttempts: *maxAttempts},
		TreeSearch:       *treeSearch,
		TreeOpts:         vade.TreeSearchOptions{Branches: 3, AttemptsPerBranch: 2},
		MaxContextLemmas: *maxContextLemmas,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "error proving batch: %v\n", err)
		return 2
	}
	for _, outcome := range outcomes {
		if outcome.EpistemicStatus == "PROVED" && outcome.VerifiedByLean {
			sum.Proved++
		} else if outcome.EpistemicStatus == "REFUTED" && outcome.VerifiedByLean {
			sum.Refuted++
		}
		sum.Outcomes = append(sum.Outcomes, outcome)
		if !*asJSON {
			used := ""
			if len(outcome.UsedLemmas) > 0 {
				used = " used=" + strings.Join(outcome.UsedLemmas, ",")
			}
			subs := ""
			if len(outcome.SubLemmas) > 0 {
				subs = " sub_lemmas=" + strings.Join(outcome.SubLemmas, ",")
			}
			cex := ""
			if outcome.Counterexample != "" {
				cex = " counterexample=" + outcome.Counterexample
			}
			fmt.Printf("[%s] %s attempts=%d elapsed=%dms%s%s%s\n",
				outcome.EpistemicStatus, outcome.Name, outcome.Attempts, outcome.ElapsedMs, used, subs, cex)
		}
	}

	sum.LibrarySize = len(lib.Names())
	if escProposer != nil {
		st := escProposer.Stats()
		sum.Escalation = &st
	}
	if *libraryPath != "" && sum.LibrarySize > 0 {
		if err := lib.SaveJSONL(*libraryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving library %q: %v\n", *libraryPath, err)
			return 2
		}
	}
	if stratMem != nil && stratMem.Len() > 0 {
		if err := stratMem.SaveJSONL(*strategyMemoryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving strategy memory %q: %v\n", *strategyMemoryPath, err)
			return 2
		}
	}

	if *asJSON {
		b, _ := json.MarshalIndent(sum, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("LEAN-PROVE DONE: proved=%d refuted=%d total=%d library_size=%d\n", sum.Proved, sum.Refuted, sum.Total, sum.LibrarySize)
	}

	if sum.Proved < sum.Total {
		return 1
	}
	return 0
}

func cmdVADELeanBench(args []string) int {
	defaultBase := "https://api.arena.ai/v1"
	if envBase := strings.TrimSpace(os.Getenv("NOETHER_LLM_BASE_URL")); envBase != "" {
		defaultBase = envBase
	}

	fs := flag.NewFlagSet("vade lean-bench", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	suiteName := fs.String("suite", "frontier", "benchmark suite: frontier|frontier30|apex40|compose30|universal40|analysis40|olympiad30|master50|int|all")
	filePath := fs.String("file", "", "load external JSON/JSONL benchmark suite instead of built-in --suite")
	baselinePath := fs.String("baseline", "", "optional previous benchmark JSON report for regression diffing")
	failOnRegression := fs.Bool("fail-on-regression", false, "exit non-zero if any previously verified theorem regressed")
	proposerKind := fs.String("proposer", "offline", "proposer backend: offline|http")
	apiBase := fs.String("api-base", defaultBase, "OpenAI-compatible base URL (for --proposer=http)")
	apiKeyEnv := fs.String("api-key-env", "ARENA_API_KEY", "environment variable holding API key (for --proposer=http)")
	model := fs.String("model", "claude-sonnet-5-6", "model identifier (for --proposer=http)")
	escalateModel := fs.String("escalate-model", "", "optional stronger model to escalate to after primary attempts fail (for --proposer=http)")
	workers := fs.Int("workers", 2, "parallel worker count (1..8)")
	passes := fs.Int("passes", 1, "curriculum carryover passes (1..4; >1 retries UNKNOWN items when library grows)")
	maxAttempts := fs.Int("max-attempts", 4, "max repair attempts per conjecture")
	timeoutSec := fs.Int("timeout", 45, "HTTP request timeout in seconds")
	decompose := fs.Bool("decompose", true, "enable automatic sub-lemma decomposition")
	treeSearch := fs.Bool("tree-search", false, "enable branching proof-tree search with backtracking")
	maxSubLemmas := fs.Int("max-sublemmas", 3, "maximum helper sub-lemmas when decomposing (1..5)")
	maxContextLemmas := fs.Int("max-context-lemmas", 16, "max relevant prior lemmas per preamble (0=all)")
	libraryPath := fs.String("library", "", "optional JSONL lemma library path")
	strategyMemoryPath := fs.String("strategy-memory", "", "optional JSONL strategy memory path")
	prelude := fs.Bool("prelude", false, "preload Noether's verified zero-Mathlib foundational lemmas into the library")
	outDir := fs.String("out", ".noether-lean-bench", "directory for generated .lean files")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	suiteExplicit := false
	fs.Visit(func(f *flag.Flag) {
		if f.Name == "suite" {
			suiteExplicit = true
		}
	})

	if *workers < 1 || *workers > 8 || *passes < 1 || *passes > 4 || *maxAttempts <= 0 || *timeoutSec <= 0 || *maxSubLemmas < 1 || *maxSubLemmas > 5 || *maxContextLemmas < 0 {
		fmt.Fprintln(os.Stderr, "error: invalid numeric flag bounds for vade lean-bench")
		return 2
	}

	var stratMem *vade.StrategyMemory
	if *strategyMemoryPath != "" {
		stratMem = vade.NewStrategyMemory()
		if _, statErr := os.Stat(*strategyMemoryPath); statErr == nil {
			if err := stratMem.LoadJSONL(*strategyMemoryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading strategy memory %q: %v\n", *strategyMemoryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating strategy memory %q: %v\n", *strategyMemoryPath, statErr)
			return 2
		}
	}

	var proposer vade.LeanProposer
	var decomposer vade.LeanDecomposer
	switch strings.ToLower(strings.TrimSpace(*proposerKind)) {
	case "offline":
		proposer = vade.OfflineTacticProposer{}
		if *decompose {
			decomposer = vade.OfflinePatternDecomposer{}
		}
		if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(proposer, stratMem)
		}
	case "http":
		apiKey := os.Getenv(*apiKeyEnv)
		if apiKey == "" {
			fmt.Fprintf(os.Stderr, "error: environment variable %s is unset or empty for --proposer=http\n", *apiKeyEnv)
			return 2
		}
		primary := &vade.HTTPChatLeanProposer{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		if strings.TrimSpace(*escalateModel) != "" {
			escalated := &vade.HTTPChatLeanProposer{
				BaseURL: *apiBase,
				Model:   strings.TrimSpace(*escalateModel),
				APIKey:  apiKey,
				Timeout: time.Duration(*timeoutSec) * time.Second,
			}
			proposer = vade.NewEscalatingProposer(stratMem, primary, escalated, 2)
		} else if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(primary, stratMem)
		} else {
			proposer = primary
		}
		if *decompose {
			decomposer = &vade.HTTPChatLeanDecomposer{
				BaseURL:      *apiBase,
				Model:        *model,
				APIKey:       apiKey,
				Timeout:      time.Duration(*timeoutSec) * time.Second,
				MaxSubLemmas: *maxSubLemmas,
			}
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --proposer %q (expected offline|http)\n", *proposerKind)
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	lib := vade.NewLemmaLibrary()
	if *libraryPath != "" {
		if _, statErr := os.Stat(*libraryPath); statErr == nil {
			if err := lib.LoadJSONL(*libraryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading library %q: %v\n", *libraryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating library %q: %v\n", *libraryPath, statErr)
			return 2
		}
	}
	if *prelude {
		vade.LoadPreludeInto(lib)
	}

	var suite []vade.BenchmarkCase
	reportSuite := strings.ToLower(strings.TrimSpace(*suiteName))
	if fp := strings.TrimSpace(*filePath); fp != "" {
		suite, err = vade.LoadBenchmarkCasesFromFile(fp)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error loading benchmark file %q: %v\n", fp, err)
			return 2
		}
		if !suiteExplicit || reportSuite == "" {
			reportSuite = filepath.Base(fp)
		}
	} else {
		suite, err = vade.ResolveBenchmarkSuite(*suiteName)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}
	for i := range suite {
		suite[i].Conjecture.MaxAttempts = *maxAttempts
	}

	rep, err := vade.RunFrontierBenchmark(context.Background(), suite, lib, proposer, decomposer, vade.BatchConfig{
		Workers:          *workers,
		LeanBin:          leanBin,
		OutDir:           *outDir,
		Decompose:        *decompose,
		DecomposeOpts:    vade.DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: *maxSubLemmas, SubAttempts: *maxAttempts},
		TreeSearch:       *treeSearch,
		TreeOpts:         vade.TreeSearchOptions{Branches: 3, AttemptsPerBranch: 2},
		MaxContextLemmas: *maxContextLemmas,
		Passes:           *passes,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running benchmark: %v\n", err)
		return 1
	}
	rep.Suite = reportSuite

	if *baselinePath != "" {
		rawBase, rerr := os.ReadFile(*baselinePath)
		if rerr != nil {
			fmt.Fprintf(os.Stderr, "error reading baseline %q: %v\n", *baselinePath, rerr)
			return 2
		}
		var baseRep vade.BenchmarkReport
		if uerr := json.Unmarshal(rawBase, &baseRep); uerr != nil {
			fmt.Fprintf(os.Stderr, "error parsing baseline %q: %v\n", *baselinePath, uerr)
			return 2
		}
		cmp := vade.CompareBenchmarkReports(&baseRep, rep)
		rep.Comparison = &cmp
	}

	if *libraryPath != "" && len(lib.Names()) > 0 {
		if err := lib.SaveJSONL(*libraryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving library %q: %v\n", *libraryPath, err)
			return 2
		}
	}
	if stratMem != nil && stratMem.Len() > 0 {
		if err := stratMem.SaveJSONL(*strategyMemoryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving strategy memory %q: %v\n", *strategyMemoryPath, err)
			return 2
		}
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("LEAN-BENCH [%s] DONE: total=%d proved=%d/%d (%.1f%%) refuted=%d/%d (%.1f%%, zero_call=%d) decomposed=%d memory_hits=%d library_size=%d elapsed=%dms\n",
			rep.Suite, rep.Total, rep.Proved, rep.ExpectedTrue, rep.TrueProveRate*100,
			rep.Refuted, rep.ExpectedFalse, rep.FalseCatchRate*100, rep.ZeroCallRefutations,
			rep.DecomposedCount, rep.MemoryHits, rep.LibrarySize, rep.ElapsedMs)
		if rep.Comparison != nil {
			fmt.Printf("  DIFF vs baseline: proved_delta=%+d refuted_delta=%+d elapsed_delta=%+dms newly_proved=%d regressions=%d\n",
				rep.Comparison.ProvedDelta, rep.Comparison.RefutedDelta, rep.Comparison.ElapsedDeltaMs,
				len(rep.Comparison.NewlyProved), len(rep.Comparison.Regressions))
		}
	}
	if *failOnRegression && rep.Comparison != nil && len(rep.Comparison.Regressions) > 0 {
		return 1
	}
	return 0
}

func cmdVADELeanDiscover(args []string) int {
	defaultBase := "https://api.arena.ai/v1"
	if envBase := strings.TrimSpace(os.Getenv("NOETHER_LLM_BASE_URL")); envBase != "" {
		defaultBase = envBase
	}

	fs := flag.NewFlagSet("vade lean-discover", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	domain := fs.String("domain", "mixed", "discovery domain: mixed|number_theory|algebra|int|divisibility|primes|sums|combinatorics|recurrences|graph_theory|pell_diophantine|prime_field|extremal_graphs|composed_theorems")
	rounds := fs.Int("rounds", 3, "number of autonomous discovery rounds (1..20)")
	perRound := fs.Int("per-round", 4, "candidate conjectures per round (1..20)")
	proposerKind := fs.String("proposer", "offline", "backend: offline|http")
	apiBase := fs.String("api-base", defaultBase, "OpenAI-compatible base URL (for --proposer=http)")
	apiKeyEnv := fs.String("api-key-env", "ARENA_API_KEY", "environment variable holding API key (for --proposer=http)")
	model := fs.String("model", "claude-sonnet-5-6", "primary model identifier (for --proposer=http)")
	escalateModel := fs.String("escalate-model", "", "optional stronger model to escalate to after primary attempts fail (for --proposer=http)")
	workers := fs.Int("workers", 2, "parallel worker count (1..8)")
	maxAttempts := fs.Int("max-attempts", 4, "max repair attempts per conjecture")
	timeoutSec := fs.Int("timeout", 45, "HTTP request timeout in seconds")
	decompose := fs.Bool("decompose", true, "enable automatic sub-lemma decomposition")
	treeSearch := fs.Bool("tree-search", false, "enable branching proof-tree search with backtracking")
	maxSubLemmas := fs.Int("max-sublemmas", 3, "maximum helper sub-lemmas when decomposing (1..5)")
	maxContextLemmas := fs.Int("max-context-lemmas", 16, "max relevant prior lemmas per preamble (0=all)")
	prelude := fs.Bool("prelude", true, "preload Noether's 17 verified zero-Mathlib foundational Nat lemmas into the library")
	libraryPath := fs.String("library", "", "optional JSONL lemma library path")
	strategyMemoryPath := fs.String("strategy-memory", "", "optional JSONL strategy memory path")
	outDir := fs.String("out", ".noether-lean-discover", "directory for generated .lean files")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *rounds < 1 || *rounds > 20 || *perRound < 1 || *perRound > 20 ||
		*workers < 1 || *workers > 8 || *maxAttempts <= 0 || *timeoutSec <= 0 ||
		*maxSubLemmas < 1 || *maxSubLemmas > 5 || *maxContextLemmas < 0 {
		fmt.Fprintln(os.Stderr, "error: invalid numeric flag bounds for vade lean-discover")
		return 2
	}

	var stratMem *vade.StrategyMemory
	if *strategyMemoryPath != "" {
		stratMem = vade.NewStrategyMemory()
		if _, statErr := os.Stat(*strategyMemoryPath); statErr == nil {
			if err := stratMem.LoadJSONL(*strategyMemoryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading strategy memory %q: %v\n", *strategyMemoryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating strategy memory %q: %v\n", *strategyMemoryPath, statErr)
			return 2
		}
	}

	var generator vade.LeanConjectureGenerator
	var proposer vade.LeanProposer
	var decomposer vade.LeanDecomposer
	switch strings.ToLower(strings.TrimSpace(*proposerKind)) {
	case "offline":
		generator = vade.OfflineConjectureGenerator{}
		proposer = vade.OfflineTacticProposer{}
		if *decompose {
			decomposer = vade.OfflinePatternDecomposer{}
		}
		if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(proposer, stratMem)
		}
	case "http":
		apiKey := os.Getenv(*apiKeyEnv)
		if apiKey == "" {
			fmt.Fprintf(os.Stderr, "error: environment variable %s is unset or empty for --proposer=http\n", *apiKeyEnv)
			return 2
		}
		generator = &vade.HTTPChatConjectureGenerator{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		primary := &vade.HTTPChatLeanProposer{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		if strings.TrimSpace(*escalateModel) != "" {
			escalated := &vade.HTTPChatLeanProposer{
				BaseURL: *apiBase,
				Model:   strings.TrimSpace(*escalateModel),
				APIKey:  apiKey,
				Timeout: time.Duration(*timeoutSec) * time.Second,
			}
			proposer = vade.NewEscalatingProposer(stratMem, primary, escalated, 2)
		} else if stratMem != nil {
			proposer = vade.NewMemoryGuidedProposer(primary, stratMem)
		} else {
			proposer = primary
		}
		if *decompose {
			decomposer = &vade.HTTPChatLeanDecomposer{
				BaseURL:      *apiBase,
				Model:        *model,
				APIKey:       apiKey,
				Timeout:      time.Duration(*timeoutSec) * time.Second,
				MaxSubLemmas: *maxSubLemmas,
			}
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --proposer %q (expected offline|http)\n", *proposerKind)
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	lib := vade.NewLemmaLibrary()
	if *libraryPath != "" {
		if _, statErr := os.Stat(*libraryPath); statErr == nil {
			if err := lib.LoadJSONL(*libraryPath); err != nil {
				fmt.Fprintf(os.Stderr, "error loading library %q: %v\n", *libraryPath, err)
				return 2
			}
		} else if !errors.Is(statErr, os.ErrNotExist) {
			fmt.Fprintf(os.Stderr, "error stating library %q: %v\n", *libraryPath, statErr)
			return 2
		}
	}
	if *prelude {
		vade.LoadPreludeInto(lib)
	}

	rep, err := vade.RunDiscoveryLoop(context.Background(), vade.DiscoveryConfig{
		Domain:             *domain,
		Rounds:             *rounds,
		CandidatesPerRound: *perRound,
		MaxAttempts:        *maxAttempts,
		Batch: vade.BatchConfig{
			Workers:          *workers,
			LeanBin:          leanBin,
			OutDir:           *outDir,
			Decompose:        *decompose,
			DecomposeOpts:    vade.DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: *maxSubLemmas, SubAttempts: *maxAttempts},
			TreeSearch:       *treeSearch,
			TreeOpts:         vade.TreeSearchOptions{Branches: 3, AttemptsPerBranch: 2},
			MaxContextLemmas: *maxContextLemmas,
		},
	}, lib, generator, proposer, decomposer)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running discovery loop: %v\n", err)
		return 1
	}

	if *libraryPath != "" && len(lib.Names()) > 0 {
		if err := lib.SaveJSONL(*libraryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving library %q: %v\n", *libraryPath, err)
			return 2
		}
	}
	if stratMem != nil && stratMem.Len() > 0 {
		if err := stratMem.SaveJSONL(*strategyMemoryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error saving strategy memory %q: %v\n", *strategyMemoryPath, err)
			return 2
		}
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("LEAN-DISCOVER DONE: domain=%s rounds=%d/%d generated=%d skipped=%d proved=%d refuted=%d (zero_call=%d) unknown=%d library=%d->%d elapsed=%dms\n",
			rep.Domain, rep.RoundsCompleted, rep.RoundsRequested,
			rep.TotalGenerated, rep.TotalSkipped, rep.TotalProved, rep.TotalRefuted,
			rep.ZeroCallRefutations, rep.TotalUnknown,
			rep.LibrarySizeBefore, rep.LibrarySizeAfter, rep.ElapsedMs)
	}
	return 0
}

func cmdVADELeanExport(args []string) int {
	fs := flag.NewFlagSet("vade lean-export", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	libraryPath := fs.String("library", "", "optional JSONL lemma library path to export")
	prelude := fs.Bool("prelude", true, "include Noether's verified zero-Mathlib Prelude lemmas")
	bundle := fs.Bool("bundle", false, "also emit a tamper-evident SHA-256 .bundle.json manifest alongside --out")
	outPath := fs.String("out", "", "output standalone .lean theory file path (required)")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*outPath) == "" {
		fmt.Fprintln(os.Stderr, "error: --out=<Theory.lean> is required for vade lean-export")
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	lib := vade.NewLemmaLibrary()
	if *prelude {
		vade.LoadPreludeInto(lib)
	}
	if *libraryPath != "" {
		loaded := vade.NewLemmaLibrary()
		if err := loaded.LoadJSONL(*libraryPath); err != nil {
			fmt.Fprintf(os.Stderr, "error loading library %q: %v\n", *libraryPath, err)
			return 2
		}
		for _, l := range loaded.All() {
			if !lib.Has(l.Name) {
				_ = lib.Add(l)
			}
		}
	}

	if *bundle {
		manifestPath := *outPath + ".bundle.json"
		manifest, err := vade.ExportTheoryBundle(context.Background(), lib, leanBin, *outPath, manifestPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error exporting theory bundle: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(manifest, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("LEAN-EXPORT BUNDLE DONE: theorems=%d sha256=%s theory=%s manifest=%s\n",
				manifest.TheoremCount, manifest.TheorySHA256[:16], *outPath, manifestPath)
		}
		return 0
	}

	rep, err := vade.ExportVerifiedTheory(context.Background(), lib, leanBin, *outPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error exporting verified theory: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("LEAN-EXPORT DONE: theorems=%d core_defs=%d verified=%v clean_axioms=%v out=%s elapsed=%dms\n",
			rep.TheoremCount, len(rep.CoreDefs), rep.VerifiedByLean, rep.CleanAxioms, rep.OutPath, rep.ElapsedMs)
	}
	return 0
}

func cmdVADELeanVerifyBundle(args []string) int {
	fs := flag.NewFlagSet("vade lean-verify-bundle", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	manifestPath := fs.String("manifest", "", "path to .bundle.json manifest (required)")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*manifestPath) == "" {
		fmt.Fprintln(os.Stderr, "error: --manifest=<Theory.lean.bundle.json> is required for vade lean-verify-bundle")
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	rep, err := vade.VerifyTheoryBundle(context.Background(), *manifestPath, leanBin)
	if err != nil {
		fmt.Fprintf(os.Stderr, "BUNDLE VERIFY FAILED: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("BUNDLE VERIFY PASS: theorems=%d sha256_match=%v purity=%v lean_verified=%v clean_axioms=%v elapsed=%dms\n",
			rep.TheoremCount, rep.SHA256Match, rep.PurityPassed, rep.LeanVerified, rep.AxiomsClean, rep.ElapsedMs)
	}
	return 0
}

func cmdVADELeanCampaign(args []string) int {
	defaultBase := "https://api.arena.ai/v1"
	if envBase := strings.TrimSpace(os.Getenv("NOETHER_LLM_BASE_URL")); envBase != "" {
		defaultBase = envBase
	}

	fs := flag.NewFlagSet("vade lean-campaign", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	workspace := fs.String("workspace", "", "persistent campaign workspace directory (required)")
	domainsCSV := fs.String("domains", "number_theory,int,divisibility,algebra", "comma-separated domains to explore")
	perDomain := fs.Int("per-domain", 3, "candidate conjectures per domain per session (1..12)")
	proposerKind := fs.String("proposer", "offline", "backend: offline|http")
	apiBase := fs.String("api-base", defaultBase, "OpenAI-compatible base URL (for --proposer=http)")
	apiKeyEnv := fs.String("api-key-env", "ARENA_API_KEY", "environment variable holding API key (for --proposer=http)")
	model := fs.String("model", "claude-sonnet-5-6", "primary model identifier (for --proposer=http)")
	escalateModel := fs.String("escalate-model", "", "optional stronger model to escalate to after primary attempts fail")
	workers := fs.Int("workers", 2, "parallel worker count (1..8)")
	maxAttempts := fs.Int("max-attempts", 4, "max repair attempts per conjecture")
	timeoutSec := fs.Int("timeout", 45, "HTTP request timeout in seconds")
	decompose := fs.Bool("decompose", true, "enable automatic sub-lemma decomposition")
	maxSubLemmas := fs.Int("max-sublemmas", 3, "maximum helper sub-lemmas when decomposing (1..5)")
	maxContextLemmas := fs.Int("max-context-lemmas", 16, "max relevant prior lemmas per preamble (0=all)")
	prelude := fs.Bool("prelude", true, "preload Noether's 41 verified zero-Mathlib Prelude lemmas")
	sealBundle := fs.Bool("seal-bundle", true, "export and SHA-256 verify theory.lean + theory.lean.bundle.json at end of session")
	leanBinFlag := fs.String("lean-bin", "", "path to lean binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*workspace) == "" {
		fmt.Fprintln(os.Stderr, "error: --workspace=<dir> is required for vade lean-campaign")
		return 2
	}
	if *perDomain < 1 || *perDomain > 12 || *workers < 1 || *workers > 8 || *maxAttempts <= 0 || *timeoutSec <= 0 || *maxSubLemmas < 1 || *maxSubLemmas > 5 || *maxContextLemmas < 0 {
		fmt.Fprintln(os.Stderr, "error: invalid numeric flag bounds for vade lean-campaign")
		return 2
	}

	var domains []string
	for _, raw := range strings.Split(*domainsCSV, ",") {
		d := strings.TrimSpace(raw)
		if d != "" {
			domains = append(domains, d)
		}
	}
	if len(domains) == 0 {
		fmt.Fprintln(os.Stderr, "error: --domains must specify at least one domain")
		return 2
	}

	stratMem := vade.NewStrategyMemory()
	var generator vade.LeanConjectureGenerator
	var proposer vade.LeanProposer
	var decomposer vade.LeanDecomposer
	switch strings.ToLower(strings.TrimSpace(*proposerKind)) {
	case "offline":
		generator = vade.OfflineConjectureGenerator{}
		proposer = vade.NewMemoryGuidedProposer(vade.OfflineTacticProposer{}, stratMem)
		if *decompose {
			decomposer = vade.OfflinePatternDecomposer{}
		}
	case "http":
		apiKey := os.Getenv(*apiKeyEnv)
		if apiKey == "" {
			fmt.Fprintf(os.Stderr, "error: environment variable %s is unset or empty for --proposer=http\n", *apiKeyEnv)
			return 2
		}
		generator = &vade.HTTPChatConjectureGenerator{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		primary := &vade.HTTPChatLeanProposer{
			BaseURL: *apiBase,
			Model:   *model,
			APIKey:  apiKey,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
		if strings.TrimSpace(*escalateModel) != "" {
			escalated := &vade.HTTPChatLeanProposer{
				BaseURL: *apiBase,
				Model:   strings.TrimSpace(*escalateModel),
				APIKey:  apiKey,
				Timeout: time.Duration(*timeoutSec) * time.Second,
			}
			proposer = vade.NewEscalatingProposer(stratMem, primary, escalated, 2)
		} else {
			proposer = vade.NewMemoryGuidedProposer(primary, stratMem)
		}
		if *decompose {
			decomposer = &vade.HTTPChatLeanDecomposer{
				BaseURL:      *apiBase,
				Model:        *model,
				APIKey:       apiKey,
				Timeout:      time.Duration(*timeoutSec) * time.Second,
				MaxSubLemmas: *maxSubLemmas,
			}
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --proposer %q (expected offline|http)\n", *proposerKind)
		return 2
	}

	leanBin, err := resolveLeanBin(*leanBinFlag)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	rep, err := vade.RunLeanResearchCampaign(context.Background(), vade.LeanCampaignConfig{
		WorkspaceDir:        *workspace,
		Domains:             domains,
		CandidatesPerDomain: *perDomain,
		MaxAttempts:         *maxAttempts,
		IncludePrelude:      *prelude,
		SealBundle:          *sealBundle,
		Batch: vade.BatchConfig{
			Workers:          *workers,
			LeanBin:          leanBin,
			Decompose:        *decompose,
			DecomposeOpts:    vade.DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: *maxSubLemmas, SubAttempts: *maxAttempts},
			MaxContextLemmas: *maxContextLemmas,
		},
	}, generator, proposer, decomposer, stratMem)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-campaign: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		sha := rep.BundleSHA256
		if len(sha) > 16 {
			sha = sha[:16]
		}
		fmt.Printf("LEAN-CAMPAIGN SESSION #%d DONE: new=%d rescued=%d refuted=%d (zero_call=%d) frontier=%d library=%d->%d bundle_verified=%v sha256=%s elapsed=%dms\n",
			rep.SessionNumber, len(rep.NewTheorems), len(rep.FrontierRescued),
			rep.RefutedThisSession, rep.ZeroCallRefutations, rep.FrontierRemaining,
			rep.LibrarySizeBefore, rep.LibrarySizeAfter, rep.BundleVerified, sha, rep.ElapsedMs)
	}
	return 0
}

func cmdVADELeanReport(args []string) int {
	fs := flag.NewFlagSet("vade lean-report", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	workspace := fs.String("workspace", "", "campaign workspace directory to inspect (required)")
	outPath := fs.String("out", "", "optional path to write Markdown report (e.g., REPORT.md)")
	asJSON := fs.Bool("json", false, "output structured JSON summary")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*workspace) == "" {
		fmt.Fprintln(os.Stderr, "error: --workspace=<dir> is required for vade lean-report")
		return 2
	}

	sum, err := vade.InspectResearchWorkspace(*workspace)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error inspecting workspace: %v\n", err)
		return 1
	}

	md := vade.RenderResearchReportMarkdown(sum)
	if strings.TrimSpace(*outPath) != "" {
		if err := os.MkdirAll(filepath.Dir(*outPath), 0o755); err != nil {
			fmt.Fprintf(os.Stderr, "error creating report dir: %v\n", err)
			return 2
		}
		if err := os.WriteFile(*outPath, []byte(md), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "error writing report %q: %v\n", *outPath, err)
			return 2
		}
	}

	if *asJSON {
		b, _ := json.MarshalIndent(sum, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Print(md)
	}
	return 0
}

func cmdVADELeanLearn(args []string) int {
	fs := flag.NewFlagSet("vade lean-learn", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	target := fs.String("target", "collatz", "open problem target ID or Lean name (collatz|goldbach|legendre|twin_primes|odd_perfect|brocard|erdos_straus|beal|bunyakovsky_sq1|sophie_germain|mersenne_primes|fermat_composites|all)")
	listOpen := fs.Bool("list-open", false, "list all registered genuine unsolved open problems and exit")
	rounds := fs.Int("rounds", 3, "number of learning rounds to execute this invocation (continues from existing memory)")
	maxModBits := fs.Int("max-mod-bits", 8, "max modulus bit-depth for Terras congruence-descent discovery")
	outDir := fs.String("out", "discoveries/frontier_learn", "output directory for frontier_memory.jsonl and frontier_report.json")
	leanBinFlag := fs.String("lean-bin", "lean", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean when set to lean)")
	workers := fs.Int("workers", 4, "parallel Lean verification workers")
	asJSON := fs.Bool("json", false, "output structured JSON report to stdout")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *listOpen {
		probs := vade.OpenFrontierRegistry()
		if *asJSON {
			b, _ := json.MarshalIndent(probs, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("%-17s  %-14s  %-40s  %s\n", "ID", "STATUS", "LEAN NAME", "TITLE")
		fmt.Printf("%-17s  %-14s  %-40s  %s\n", strings.Repeat("-", 17), strings.Repeat("-", 14), strings.Repeat("-", 40), strings.Repeat("-", 30))
		for _, p := range probs {
			fmt.Printf("%-17s  %-14s  %-40s  %s\n", p.ID, p.KnownStatus, p.Name, p.Title)
		}
		return 0
	}

	if *rounds <= 0 {
		fmt.Fprintln(os.Stderr, "error: --rounds must be >= 1")
		return 2
	}
	if *maxModBits <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-mod-bits must be >= 1")
		return 2
	}
	if *workers <= 0 {
		fmt.Fprintln(os.Stderr, "error: --workers must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	targetID := strings.TrimSpace(*target)
	if strings.EqualFold(targetID, "all") {
		reports, err := vade.RunAllFrontierLearning(context.Background(), vade.FrontierLearnConfig{
			Rounds:             *rounds,
			MaxModBits:         *maxModBits,
			OutDir:             *outDir,
			LeanBin:            leanBin,
			Workers:            *workers,
			AttemptTargetFirst: true,
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running lean-learn --target=all: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(reports, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("%-17s | %-13s | %6s | %4s | %4s | %5s | %4s | %6s | %10s | %4s | %6s | %-18s | %5s\n",
			"ID", "STATUS", "ROUNDS", "INV", "DESC", "BOUND", "REF", "REUSED", "DENSITY", "OBST", "PRIORS", "BEST_PATH", "CHAIN")
		fmt.Printf("%s\n", strings.Repeat("-", 142))
		for _, rep := range reports {
			densityStr := fmt.Sprintf("%.2f%%", rep.DensityPct)
			bestPath := rep.RecommendedNextPath
			if bestPath == "" {
				bestPath = "-"
			}
			priorsStr := "-"
			if rep.CrossProblemSources > 0 {
				priorsStr = fmt.Sprintf("%d", rep.CrossProblemSources)
			}
			fmt.Printf("%-17s | %-13s | %6d | %4d | %4d | %5d | %4d | %6d | %10s | %4d | %6s | %-18s | %5v\n",
				rep.TargetID, rep.TargetStatus, rep.RoundsCompleted,
				rep.InvariantCount, rep.CongruenceDescentCount, rep.BoundedCheckCount,
				rep.TotalRefutedHypotheses, rep.ReusedFromMemoryCount,
				densityStr, rep.OpenObstructionsCount, priorsStr, bestPath, rep.MemoryChainValid)
		}
		return 0
	}

	rep, err := vade.RunFrontierLearning(context.Background(), vade.FrontierLearnConfig{
		TargetID:           targetID,
		Rounds:             *rounds,
		MaxModBits:         *maxModBits,
		OutDir:             *outDir,
		LeanBin:            leanBin,
		Workers:            *workers,
		AttemptTargetFirst: true,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-learn: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	newLearned := 0
	newRefuted := 0
	for _, r := range rep.RoundHistory {
		newLearned += r.NewLearned
		newRefuted += r.NewRefuted
	}

	fmt.Printf("Target:                 %s (%s)\n", rep.TargetID, rep.TargetName)
	fmt.Printf("Status:                 %s\n", rep.TargetStatus)
	fmt.Printf("Rounds Completed:       %d (executed %d this run)\n", rep.RoundsCompleted, len(rep.RoundHistory))
	fmt.Printf("Learned Theorems:       +%d new / %d total\n", newLearned, rep.TotalLearnedTheorems)
	fmt.Printf("  Invariants:           %d\n", rep.InvariantCount)
	fmt.Printf("  Congruence Descent:   %d\n", rep.CongruenceDescentCount)
	fmt.Printf("  Bounded Checks:       %d\n", rep.BoundedCheckCount)
	fmt.Printf("Refuted Hypotheses:     +%d new / %d total\n", newRefuted, rep.TotalRefutedHypotheses)
	fmt.Printf("Reused from Memory:     %d\n", rep.ReusedFromMemoryCount)
	fmt.Printf("Verified Artifacts:     %d\n", rep.TotalVerifiedArtifacts)
	if rep.DensityDen > 0 {
		fmt.Printf("Exact Proved Density:   %d/%d = %.4f%%\n", rep.DensityNum, rep.DensityDen, rep.DensityPct)
	}
	if rep.RecommendedNextPath != "" {
		fmt.Printf("Recommended Path:       %s\n", rep.RecommendedNextPath)
	}
	if rep.PathSelectionReason != "" {
		fmt.Printf("Path Reason:            %s\n", rep.PathSelectionReason)
	}
	if rep.CrossProblemPriorPath != "" {
		noun := "problems"
		if rep.CrossProblemSources == 1 {
			noun = "problem"
		}
		fmt.Printf("Meta Prior:             %s (%d sibling %s)\n", rep.CrossProblemPriorPath, rep.CrossProblemSources, noun)
	}
	if rep.MetaInsight != "" {
		fmt.Printf("Meta Insight:           %s\n", rep.MetaInsight)
	}
	fmt.Printf("Open Obstructions:      %d\n", rep.OpenObstructionsCount)
	sampleLimit := len(rep.SampleOpenObstructions)
	if sampleLimit > 5 {
		sampleLimit = 5
	}
	for i := 0; i < sampleLimit; i++ {
		obs := rep.SampleOpenObstructions[i]
		if obs.Modulus > 0 {
			fmt.Printf("  - %d mod %d: %s\n", obs.Residue, obs.Modulus, obs.Description)
		} else {
			fmt.Printf("  - %s\n", obs.Description)
		}
	}
	fmt.Printf("Memory Hash Chain:      valid=%v\n", rep.MemoryChainValid)
	fmt.Printf("Memory File:            %s\n", rep.MemoryFile)
	fmt.Printf("Report File:            %s\n", filepath.Join(*outDir, "frontier_report.json"))
	return 0
}

func cmdVADELeanSubstrate(args []string) int {
	fs := flag.NewFlagSet("vade lean-substrate", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	leanBinFlag := fs.String("lean-bin", "lean", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean when set to lean)")
	lakeDir := fs.String("lake-dir", "", "optional pinned Lake/Mathlib workspace directory")
	verifySmoke := fs.Bool("verify-smoke", false, "build Lake substrate, index declarations, audit smoke theorem axioms, and verify reproducibility")
	manifestOut := fs.String("manifest-out", "", "optional path to write deterministic reproducible library manifest JSON")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	if *verifySmoke {
		dir := strings.TrimSpace(*lakeDir)
		if dir == "" {
			dir = "substrate"
		}
		rep, verr := vade.VerifySubstrateSmoke(context.Background(), leanBin, dir, strings.TrimSpace(*manifestOut))
		if *asJSON && rep != nil {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
		}
		if verr != nil {
			fmt.Fprintf(os.Stderr, "error verifying lean substrate: %v\n", verr)
			return 1
		}
		if !*asJSON {
			passedChecks := 0
			for _, sc := range rep.SmokeChecks {
				if sc.Passed {
					passedChecks++
				}
			}
			modules := 0
			decls := 0
			if rep.Index != nil {
				modules = rep.Index.ModuleCount
				decls = rep.Index.DeclCount
			}
			if rep.Probe != nil {
				fmt.Printf("Lean Binary:      %s (%s)\n", rep.Probe.LeanBin, rep.Probe.LeanVersion)
				fmt.Printf("Toolchain ID:     %s\n", rep.Probe.ToolchainID)
			}
			fmt.Printf("Lake Dir:         %s\n", dir)
			fmt.Printf("Index:            modules=%d declarations=%d\n", modules, decls)
			fmt.Printf("Lake Build:       passed=%v\n", rep.LakeBuildPassed)
			fmt.Printf("No-Sorry Clean:   %v\n", rep.NoSorryClean)
			fmt.Printf("Smoke Audit:      file=%s passed=%v (%d/%d theorems clean)\n",
				rep.SmokeFile, rep.SmokePassed, passedChecks, len(rep.SmokeChecks))
			fmt.Printf("Manifest Hash:    %s\n", rep.ManifestHash)
			if rep.ManifestPath != "" {
				fmt.Printf("Manifest Path:    %s\n", rep.ManifestPath)
			}
			fmt.Printf("Elapsed:          %dms\n", rep.ElapsedMs)
		}
		if !rep.LakeBuildPassed || !rep.SmokePassed || !rep.NoSorryClean {
			return 1
		}
		return 0
	}

	report, err := vade.ProbeLeanSubstrate(context.Background(), leanBin, strings.TrimSpace(*lakeDir))
	if err != nil {
		fmt.Fprintf(os.Stderr, "error probing lean substrate: %v\n", err)
		return 1
	}
	report.DomainCoverage = vade.AuditLibraryCoverage(report, nil)

	if *asJSON {
		b, _ := json.MarshalIndent(report, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Lean Binary:    %s (%s)\n", report.LeanBin, report.LeanVersion)
	if report.LakeBin != "" {
		fmt.Printf("Lake Binary:    %s (%s)\n", report.LakeBin, report.LakeVersion)
	}
	fmt.Printf("Toolchain ID:   %s\n", report.ToolchainID)
	fmt.Printf("Mathlib Pinned: %v", report.Pin.HasMathlib)
	if report.Pin.HasMathlib && report.Pin.MathlibRev != "" {
		fmt.Printf(" (rev=%s)", report.Pin.MathlibRev)
	}
	fmt.Println()
	fmt.Printf("Infrastructure: prelude=%d library=%d frontier=%d engines=%d\n\n",
		report.PreludeDeclCount, report.LibraryDeclCount, report.OpenFrontierCount, report.SymbolicEngineCount)

	fmt.Printf("%-24s | %-15s | %-28s | %-24s | %s\n", "DOMAIN", "STATUS", "CORE", "MATHLIB", "MISSING GAPS")
	fmt.Printf("%s\n", strings.Repeat("-", 120))
	for _, dc := range report.DomainCoverage {
		coreStr := strings.Join(dc.AvailableViaCore, ", ")
		if coreStr == "" {
			coreStr = "-"
		}
		mathlibStr := strings.Join(dc.AvailableViaMathlib, ", ")
		if mathlibStr == "" {
			mathlibStr = "-"
		}
		gapsStr := strings.Join(dc.MissingGaps, ", ")
		if gapsStr == "" {
			gapsStr = "-"
		}
		fmt.Printf("%-24s | %-15s | %-28s | %-24s | %s\n", dc.Domain, dc.Status, coreStr, mathlibStr, gapsStr)
	}
	return 0
}

func cmdVADELeanSearch(args []string) int {
	defaultBase := "https://api.arena.ai/v1"
	if envBase := strings.TrimSpace(os.Getenv("NOETHER_LLM_BASE_URL")); envBase != "" {
		defaultBase = envBase
	}

	fs := flag.NewFlagSet("vade lean-search", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	name := fs.String("name", "", "theorem identifier (required)")
	stmt := fs.String("stmt", "", "single-line Lean 4 proposition (required)")
	domain := fs.String("domain", "", "optional mathematical domain tag")
	proposerKind := fs.String("proposer", "offline", "proposer backend: offline|http")
	apiBase := fs.String("api-base", defaultBase, "OpenAI-compatible base URL (for --proposer=http)")
	apiKeyEnv := fs.String("api-key-env", "ARENA_API_KEY", "environment variable holding API key (for --proposer=http)")
	model := fs.String("model", "claude-sonnet-5-6", "model identifier (for --proposer=http)")
	workers := fs.Int("workers", 4, "parallel Lean 4 verification workers")
	maxNodes := fs.Int("max-nodes", 24, "maximum AND/OR graph nodes expanded")
	maxCalls := fs.Int("max-calls", 32, "maximum Lean 4 kernel invocations")
	timeoutSec := fs.Int("timeout", 90, "hard wall-clock budget in seconds")
	seed := fs.Int64("seed", 0, "deterministic tie-breaking seed")
	outDir := fs.String("out", "discoveries/lean_search", "output directory for .lean artifacts and trajectories.jsonl")
	resume := fs.Bool("resume", false, "resume from existing trajectories.jsonl in --out")
	lakeDir := fs.String("lake-dir", "", "optional pinned Lake/Mathlib workspace directory")
	exportRLVR := fs.String("export-rlvr", "", "optional path to export RLVR expert-iteration JSONL")
	leanBinFlag := fs.String("lean-bin", "lean", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean when set to lean)")
	asJSON := fs.Bool("json", false, "output structured JSON result")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if strings.TrimSpace(*name) == "" || strings.TrimSpace(*stmt) == "" {
		fmt.Fprintln(os.Stderr, "error: --name and --stmt are required for vade lean-search")
		return 2
	}
	if *workers <= 0 || *maxNodes <= 0 || *maxCalls <= 0 || *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --workers, --max-nodes, --max-calls, and --timeout must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	var proposer vade.LeanProposer
	switch strings.ToLower(strings.TrimSpace(*proposerKind)) {
	case "", "offline":
		proposer = vade.OfflineTacticProposer{}
	case "http":
		apiKey := strings.TrimSpace(os.Getenv(*apiKeyEnv))
		if apiKey == "" {
			fmt.Fprintf(os.Stderr, "error: environment variable %q is empty for --proposer=http\n", *apiKeyEnv)
			return 2
		}
		proposer = &vade.HTTPChatLeanProposer{
			BaseURL: *apiBase,
			APIKey:  apiKey,
			Model:   *model,
			Timeout: time.Duration(*timeoutSec) * time.Second,
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unsupported --proposer=%q (want offline|http)\n", *proposerKind)
		return 2
	}

	conj := vade.LeanConjecture{
		Name:      strings.TrimSpace(*name),
		Statement: strings.TrimSpace(*stmt),
		Domain:    strings.TrimSpace(*domain),
	}
	lib := vade.NewLemmaLibrary()
	opts := vade.ANDORSearchOptions{
		Workers:        *workers,
		MaxNodes:       *maxNodes,
		MaxLeanCalls:   *maxCalls,
		MaxWallTime:    time.Duration(*timeoutSec) * time.Second,
		Seed:           *seed,
		LakeDir:        strings.TrimSpace(*lakeDir),
		Resume:         *resume,
		ExportRLVRPath: strings.TrimSpace(*exportRLVR),
	}

	res, err := vade.RunParallelBestFirstSearch(
		context.Background(),
		conj,
		lib,
		proposer,
		vade.OfflinePatternDecomposer{},
		leanBin,
		*outDir,
		opts,
	)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-search: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	status := "UNKNOWN"
	leanPath := ""
	if res.Outcome != nil {
		status = res.Outcome.EpistemicStatus
		leanPath = res.Outcome.LeanPath
	}
	fmt.Printf("Search ID:          %s\n", res.SearchID)
	fmt.Printf("Status:             %s\n", status)
	fmt.Printf("Soundness Gate:     passed=%v\n", res.SoundnessGate.Passed)
	fmt.Printf("Graph Stats:        created=%d expanded=%d and_decomps=%d lean_calls=%d cache_hits=%d resumed=%d\n",
		res.NodesCreated, res.NodesExpanded, res.ANDDecompositions, res.LeanCalls, res.CacheHits, res.ResumedEntries)
	fmt.Printf("Pruning Stats:      certified=%d heuristic_penalties=%d\n", res.CertifiedPrunes, res.HeuristicPenalties)
	if leanPath != "" {
		fmt.Printf("Lean Artifact:      %s\n", leanPath)
	}
	fmt.Printf("Trajectory File:    %s (valid=%v)\n", res.TrajectoryFile, res.TrajectoryValid)
	if res.RLVRExportedRows > 0 {
		fmt.Printf("RLVR Exported Rows: %d\n", res.RLVRExportedRows)
	}
	fmt.Printf("Elapsed:            %dms\n", res.ElapsedMs)
	return 0
}

func cmdVADELeanCompress(args []string) int {
	fs := flag.NewFlagSet("vade lean-compress", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	trajectoriesPath := fs.String("trajectories", "", "path to hash-chained trajectories.jsonl")
	demoHeldOut := fs.Bool("demo-heldout", false, "run built-in multi-domain proof-DAG compression and equal-compute held-out benchmark")
	outDir := fs.String("out", "discoveries/lean_compress", "output directory for compression_report.json and compressed_library.jsonl")
	minUtility := fs.Float64("min-utility", 0.0, "minimum strictly-exceeded utility required to promote a verified lemma")
	maxPromoted := fs.Int("max-promoted", 8, "maximum number of promoted lemmas to cap library growth")
	leanBinFlag := fs.String("lean-bin", "lean", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean when set to lean)")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if !*demoHeldOut && strings.TrimSpace(*trajectoriesPath) == "" {
		fmt.Fprintln(os.Stderr, "error: either --demo-heldout or --trajectories=<path> is required for vade lean-compress")
		return 2
	}
	if *maxPromoted <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-promoted must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	lib := vade.NewLemmaLibrary()
	var heldOutGoals []vade.HeldOutEvalGoal
	if *demoHeldOut {
		seed, goals := vade.DefaultCompressionDemoFixture()
		for _, l := range seed {
			if addErr := lib.Add(l); addErr != nil {
				fmt.Fprintf(os.Stderr, "error loading demo seed lemma %q: %v\n", l.Name, addErr)
				return 1
			}
		}
		heldOutGoals = goals
	}

	cfg := vade.CompressionConfig{
		TrajectoriesPath: strings.TrimSpace(*trajectoriesPath),
		OutDir:           strings.TrimSpace(*outDir),
		LeanBin:          leanBin,
		MinUtility:       *minUtility,
		MaxPromoted:      *maxPromoted,
		HeldOutGoals:     heldOutGoals,
	}

	rep, err := vade.RunProofDAGCompression(context.Background(), lib, cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-compress: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("DAG Hash:           %s (nodes=%d edges=%d recurring=%d)\n",
		rep.DAGHash, rep.DAGNodeCount, rep.DAGEdgeCount, rep.RecurringSubproofCount)
	fmt.Printf("Candidates:         mined=%d kernel_verified=%d promoted=%d rolled_back=%d\n",
		rep.CandidatesMined, rep.CandidatesKernelVerified, rep.PromotedCount, rep.RolledBackCount)
	fmt.Printf("Library Size:       before=%d after=%d growth=%+d\n",
		rep.LibrarySizeBefore, rep.LibrarySizeAfter, rep.LibraryGrowth)
	fmt.Printf("Held-Out Eval:      goals=%d solved=%d->%d proof_bytes=%d->%d (delta=%+d) lean_calls=%d->%d (delta=%+d)\n",
		rep.HeldOutGoalCount,
		rep.HeldOutBaselineSolved, rep.HeldOutCompressedSolved,
		rep.HeldOutBaselineProofBytes, rep.HeldOutCompressedProofBytes, rep.HeldOutProofSizeDelta,
		rep.HeldOutBaselineLeanCalls, rep.HeldOutCompressedLeanCalls, rep.HeldOutSearchCostDelta)
	if rep.ReportPath != "" {
		fmt.Printf("Report File:        %s\n", rep.ReportPath)
	}
	if rep.PromotedLibraryPath != "" {
		fmt.Printf("Promoted Library:   %s\n", rep.PromotedLibraryPath)
	}
	fmt.Printf("Elapsed:            %dms\n", rep.ElapsedMs)
	return 0
}

func cmdVADELeanLoop(args []string) int {
	fs := flag.NewFlagSet("vade lean-loop", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	generations := fs.Int("generations", 3, "number of expert-iteration generations to run after Gen 0 baseline")
	demoEval := fs.Bool("demo-eval", false, "run built-in leakage-resistant multi-family fixture (DefaultExpertLoopFixture)")
	workers := fs.Int("workers", 4, "parallel worker count (1..8)")
	maxCalls := fs.Int("max-calls", 2, "fixed equal-compute max Lean kernel calls per held-out goal")
	maxNodes := fs.Int("max-nodes", 6, "fixed equal-compute max search nodes per held-out goal")
	seed := fs.Int64("seed", 42, "deterministic tie-breaking seed")
	outDir := fs.String("out", "discoveries/lean_loop", "output directory for checkpoints, loop_lineage.jsonl, and research_loop_report.json")
	leanBinFlag := fs.String("lean-bin", "lean", "path to lean binary (auto-detected from PATH or ~/.elan/bin/lean when set to lean)")
	lakeDir := fs.String("lake-dir", "", "optional pinned Lake workspace directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *generations <= 0 {
		fmt.Fprintln(os.Stderr, "error: --generations must be >= 1")
		return 2
	}
	if *workers <= 0 || *workers > 8 {
		fmt.Fprintln(os.Stderr, "error: --workers must be between 1 and 8")
		return 2
	}
	if *maxCalls <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-calls must be >= 1")
		return 2
	}
	if *maxNodes <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-nodes must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	_ = *demoEval
	trainGoals, heldOutGoals := vade.DefaultExpertLoopFixture()

	cfg := vade.ResearchLoopConfig{
		OutDir:              strings.TrimSpace(*outDir),
		LeanBin:             leanBin,
		LakeDir:             strings.TrimSpace(*lakeDir),
		MaxGenerations:      *generations,
		Workers:             *workers,
		MaxNodesPerGoal:     *maxNodes,
		MaxLeanCallsPerGoal: *maxCalls,
		Seed:                *seed,
		TrainGoals:          trainGoals,
		HeldOutGoals:        heldOutGoals,
	}

	lib := vade.NewLemmaLibrary()
	rep, err := vade.RunExpertIterationLoop(context.Background(), lib, cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-loop: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:       %s\n", rep.ToolchainID)
	fmt.Printf("Split Audit:        passed=%v exact_clean=%v skeleton_clean=%v train=%d held_out=%d split_hash=%s\n",
		rep.SplitAudit.Passed, rep.SplitAudit.ZeroExactOverlap, rep.SplitAudit.ZeroSkeletonOverlap,
		rep.SplitAudit.TrainCount, rep.SplitAudit.HeldOutCount, rep.SplitAudit.SplitHash)
	fmt.Println("GEN | DECISION | SOLVED | CALLS | PROOF_B | AUDITOR | AGENDA")
	for _, h := range rep.History {
		auditor := "PASS"
		if !h.Audit.Passed {
			auditor = "VETO"
		}
		fmt.Printf("%3d | %-8s | %2d/%-3d | %5d | %7d | %-7s | %s\n",
			h.Generation, h.Decision, h.HeldOutSolved, h.HeldOutTotal,
			h.HeldOutLeanCalls, h.HeldOutProofBytes, auditor, h.NextAgenda)
	}
	fmt.Printf("Equal-Compute Delta: solved=%d->%d (%+d) lean_calls=%d->%d (saved=%+d) kept=%d reverted=%d best_gen=%d\n",
		rep.BaselineSolved, rep.BestSolved, rep.SolvedDelta,
		rep.BaselineLeanCalls, rep.BestLeanCalls, rep.LeanCallsSaved,
		rep.KeptGenerations, rep.RevertedGenerations, rep.BestGeneration)
	if rep.BestCheckpointPath != "" {
		fmt.Printf("Best Checkpoint:    %s (hash=%s)\n", rep.BestCheckpointPath, rep.BestCheckpointHash)
	}
	fmt.Printf("Lineage Chain:      %s (valid=%v)\n", rep.LineageFile, rep.LineageChainValid)
	fmt.Printf("Report File:        %s\n", rep.ReportPath)
	fmt.Printf("Elapsed:            %dms\n", rep.ElapsedMs)
	return 0
}

func cmdVADELeanDist(args []string) int {
	fs := flag.NewFlagSet("vade lean-dist", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	demoCluster := fs.Bool("demo-cluster", false, "run the built-in 6-goal + 2-duplicate distributed cluster fixture")
	workers := fs.Int("workers", 4, "number of isolated sandbox workers (1..16)")
	leaseMs := fs.Int("lease-ms", 15000, "job lease TTL in milliseconds")
	maxRetries := fs.Int("max-retries", 3, "maximum attempts per job before FAILED")
	maxCalls := fs.Int("max-calls", 6, "maximum Lean calls per job")
	maxNodes := fs.Int("max-nodes", 12, "maximum search nodes per job")
	seed := fs.Int64("seed", 42, "deterministic seed")
	simulateFaults := fs.Bool("simulate-faults", false, "inject live worker crash+reclaim and duplicate completion delivery")
	bloodURL := fs.String("blood-url", "", "optional Blood Compute room base URL (strictly heuristic pre-screen)")
	bloodRoom := fs.String("blood-room", "", "optional Blood Compute room ID")
	bloodKey := fs.String("blood-key", "", "optional Blood Compute room key")
	outDir := fs.String("out", "discoveries/lean_dist", "output directory for queue log, worker sandboxes, and report")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "", "optional pinned Lake/Mathlib workspace")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *workers <= 0 || *workers > 16 {
		fmt.Fprintln(os.Stderr, "error: --workers must be between 1 and 16")
		return 2
	}
	if *leaseMs <= 0 {
		fmt.Fprintln(os.Stderr, "error: --lease-ms must be >= 1")
		return 2
	}
	if *maxRetries <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-retries must be >= 1")
		return 2
	}
	if *maxCalls <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-calls must be >= 1")
		return 2
	}
	if *maxNodes <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-nodes must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	_ = *demoCluster
	goals := vade.DefaultDistClusterFixture()

	var bloodClient *vade.BloodComputeClient
	if strings.TrimSpace(*bloodURL) != "" {
		bloodClient = vade.NewBloodComputeClient(
			strings.TrimSpace(*bloodURL),
			strings.TrimSpace(*bloodRoom),
			strings.TrimSpace(*bloodKey),
		)
	}

	cfg := vade.DistRunConfig{
		OutDir:                    strings.TrimSpace(*outDir),
		LeanBin:                   leanBin,
		LakeDir:                   strings.TrimSpace(*lakeDir),
		Workers:                   *workers,
		LeaseTTL:                  time.Duration(*leaseMs) * time.Millisecond,
		MaxRetries:                *maxRetries,
		MaxLeanCallsPerJob:        *maxCalls,
		MaxNodesPerJob:            *maxNodes,
		Seed:                      *seed,
		Goals:                     goals,
		BloodClient:               bloodClient,
		SimulateWorkerCrashOnce:   *simulateFaults,
		SimulateDuplicateDelivery: *simulateFaults,
	}

	rep, err := vade.RunDistributedSearch(context.Background(), vade.NewLemmaLibrary(), cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-dist: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:       %s\n", rep.ToolchainID)
	fmt.Printf("Cluster Summary:    workers=%d total_jobs=%d proved=%d refuted=%d failed=%d kernel_audits=%d\n",
		rep.Workers, rep.TotalJobs, rep.VerifiedProved, rep.VerifiedRefuted, rep.FailedJobs, rep.IndependentKernelAudits)
	if rep.BloodScreenStatus != "" {
		fmt.Printf("Blood Screen:       applied=%v status=%s\n", rep.BloodScreenApplied, rep.BloodScreenStatus)
	}
	fmt.Println("JOB | STATUS | ATTEMPTS | KERNEL | AXIOMS | WORKER")
	for _, j := range rep.Jobs {
		status := j.State
		kernel := "NO"
		axioms := "-"
		if j.Result != nil {
			if j.Result.EpistemicStatus != "" {
				status = j.Result.EpistemicStatus
			}
			if j.Result.VerifiedByLean && j.Result.SoundnessPassed {
				kernel = "PASS"
			}
			if strings.TrimSpace(j.Result.Axioms) != "" {
				axioms = j.Result.Axioms
			}
		}
		worker := j.LeaseOwner
		if worker == "" {
			worker = "-"
		}
		fmt.Printf("%-26s | %-8s | %8d | %-6s | %-42s | %s\n",
			j.GoalName, status, j.AttemptCount, kernel, axioms, worker)
	}
	fmt.Printf("Fault Tolerance:    reclaimed_leases=%d deduplicated_submits=%d duplicate_deliveries_ignored=%d queue_chain_valid=%v\n",
		rep.ReclaimedLeases, rep.DeduplicatedSubmits, rep.DuplicateDeliveriesIgnored, rep.QueueChainValid)
	fmt.Printf("Queue File:         %s\n", rep.QueueFile)
	fmt.Printf("Report File:        %s\n", rep.ReportPath)
	fmt.Printf("Elapsed:            %dms\n", rep.ElapsedMs)
	return 0
}

func cmdVADELeanInvent(args []string) int {
	fs := flag.NewFlagSet("vade lean-invent", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	demoInvent := fs.Bool("demo-invent", true, "run deterministic 8-candidate / 6-goal concept invention fixture")
	minNovelty := fs.Float64("min-novelty", 0.25, "minimum novelty score required for promotion [0,1]")
	minUtility := fs.Float64("min-utility", 0.5, "minimum held-out utility score required for promotion")
	maxPromoted := fs.Int("max-promoted", 4, "maximum number of concepts to promote in one run")
	maxCalls := fs.Int("max-calls", 2, "equal-compute Lean call budget per held-out goal")
	seed := fs.Int64("seed", 42, "deterministic seed")
	outDir := fs.String("out", "discoveries/lean_invent", "output directory for concept registry and reports")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "", "optional pinned Lake/Mathlib workspace")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *minNovelty < 0 || *minNovelty > 1 {
		fmt.Fprintln(os.Stderr, "error: --min-novelty must be between 0 and 1")
		return 2
	}
	if *maxPromoted <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-promoted must be >= 1")
		return 2
	}
	if *maxCalls <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-calls must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	_ = *demoInvent
	candidates, heldOut := vade.DefaultConceptInventionFixture()

	opts := vade.ConceptInventOptions{
		OutDir:      strings.TrimSpace(*outDir),
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		MinNovelty:  *minNovelty,
		MinUtility:  *minUtility,
		MaxPromoted: *maxPromoted,
		MaxCalls:    *maxCalls,
		Seed:        *seed,
	}

	rep, err := vade.RunConceptInvention(context.Background(), candidates, heldOut, opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-invent: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:       %s\n", rep.ToolchainID)
	fmt.Printf("Invention Summary:  candidates=%d elab=%d filters=%d promoted=%d rejected=%d zero_global_state=%v registry_valid=%v\n",
		rep.TotalCandidates, rep.PassedElaboration, rep.PassedFilters, rep.PromotedCount, rep.RejectedCount,
		rep.RejectedLeftZeroGlobalState, rep.RegistryChainValid)
	fmt.Printf("Held-Out Lift:      baseline=%d/%d -> promoted=%d/%d (delta=+%d, calls: %d -> %d)\n",
		rep.BaselineHeldOutSolved, rep.TotalHeldOutGoals, rep.PromotedHeldOutSolved, rep.TotalHeldOutGoals,
		rep.HeldOutSolvedDelta, rep.TotalLeanCallsBaseline, rep.TotalLeanCallsWithPromoted)
	fmt.Println("CANDIDATE | KIND | STAGE | PROMOTED | NOVELTY | UTILITY | REJECT_CODE | ZERO_STATE")
	for _, o := range rep.Outcomes {
		utilStr := "-"
		if o.Utility != nil {
			utilStr = fmt.Sprintf("%.2f", o.Utility.UtilityScore)
		}
		rej := o.RejectCode
		if rej == "" {
			rej = "-"
		}
		fmt.Printf("%-24s | %-10s | %-12s | %-8v | %7.2f | %7s | %-18s | %v\n",
			o.CandidateName, o.Kind, o.StageReached, o.Promoted, o.NoveltyScore, utilStr, rej, o.ZeroGlobalStateVerified)
	}
	fmt.Printf("Promoted Concepts:  %s\n", strings.Join(rep.PromotedNames, ", "))
	fmt.Printf("Registry File:      %s\n", rep.RegistryPath)
	fmt.Printf("Report JSON:        %s\n", rep.ReportJSONPath)
	fmt.Printf("Report Markdown:    %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:            %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADELeanPilot(args []string) int {
	fs := flag.NewFlagSet("vade lean-pilot", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	demoPilot := fs.Bool("demo-pilot", true, "run deterministic Stair 50 Scale & Research Pilots fixture")
	workers := fs.Int("workers", 4, "number of distributed worker sandboxes for scaled generations")
	generations := fs.Int("generations", 2, "number of scaled distributed generations")
	maxCalls := fs.Int("max-calls", 2, "strict equal-compute Lean call budget per goal")
	maxNodes := fs.Int("max-nodes", 8, "maximum search nodes per job")
	leaseMs := fs.Int("lease-ms", 15000, "distributed job lease TTL in milliseconds")
	maxRetries := fs.Int("max-retries", 3, "maximum retry attempts per job")
	seed := fs.Int64("seed", 42, "deterministic seed")
	simulateFaults := fs.Bool("simulate-faults", false, "inject one crash-reclaim lease expiry and one duplicate delivery")
	bloodURL := fs.String("blood-url", "", "optional Blood Compute server URL (strictly heuristic reprioritization)")
	bloodRoom := fs.String("blood-room", "", "optional Blood Compute room ID")
	bloodKey := fs.String("blood-key", "", "optional Blood Compute room key")
	outDir := fs.String("out", "discoveries/lean_pilot", "output directory for pilot manifest, RLVR JSONL, and reports")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *workers <= 0 {
		fmt.Fprintln(os.Stderr, "error: --workers must be >= 1")
		return 2
	}
	if *generations <= 0 {
		fmt.Fprintln(os.Stderr, "error: --generations must be >= 1")
		return 2
	}
	if *maxCalls <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-calls must be >= 1")
		return 2
	}
	if *maxNodes <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-nodes must be >= 1")
		return 2
	}
	if *leaseMs <= 0 {
		fmt.Fprintln(os.Stderr, "error: --lease-ms must be >= 1")
		return 2
	}
	if *maxRetries <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-retries must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	var leanBin string
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	_ = *demoPilot
	opts := vade.ResearchPilotOptions{
		OutDir:         strings.TrimSpace(*outDir),
		LeanBin:        leanBin,
		LakeDir:        strings.TrimSpace(*lakeDir),
		Workers:        *workers,
		Generations:    *generations,
		MaxCalls:       *maxCalls,
		MaxNodes:       *maxNodes,
		LeaseMs:        *leaseMs,
		MaxRetries:     *maxRetries,
		Seed:           *seed,
		SimulateFaults: *simulateFaults,
		BloodURL:       strings.TrimSpace(*bloodURL),
		BloodRoom:      strings.TrimSpace(*bloodRoom),
		BloodKey:       strings.TrimSpace(*bloodKey),
	}

	rep, err := vade.RunResearchPilot(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-pilot: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:       %s\n", rep.ToolchainID)
	fmt.Printf("Substrate:          hash=%s decls=%d smoke=%v\n",
		rep.SubstrateManifestHash, rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
	fmt.Printf("Held-Out Lift:      baseline=%d/%d -> scaled=%d/%d (lift=+%d, calls_saved=%d, throughput=%.2fx)\n",
		rep.HeldOutBaselineSolved, rep.HeldOutTotal, rep.HeldOutScaledSolved, rep.HeldOutTotal,
		rep.GeneralizationLift, rep.LeanCallsSaved, rep.ThroughputGainRatio)
	fmt.Printf("Learning Artifacts: compressed_lemmas=%d concepts=[%s] rejected_zero_state=%v\n",
		rep.PromotedCompressedLemmas, strings.Join(rep.PromotedConcepts, ", "), rep.RejectedConceptZeroState)
	fmt.Printf("RLVR Export:        rows=%d positive_binary_rewards=%d path=%s\n",
		rep.RLVRTrajectoryCount, rep.RLVRPositiveRewards, rep.RLVRTrajectoryPath)
	fmt.Printf("Soundness & Faults: audits=%d soundness=%v queue_chain=%v reclaimed=%d dup_ignored=%d\n",
		rep.IndependentKernelAudits, rep.AllSoundnessGatesPassed, rep.QueueChainValid,
		rep.ScaledGen.ReclaimedLeases, rep.ScaledGen.DuplicateDeliveriesIgnored)
	fmt.Printf("Epistemic Honesty:  open_conjecture_honesty=%v blood_pruning_class=%s\n",
		rep.OpenConjectureHonesty, rep.BloodPruningClass)
	fmt.Printf("Manifest JSON:      %s\n", rep.ManifestPath)
	fmt.Printf("Report Markdown:    %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:            %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADELeanCovering(args []string) int {
	fs := flag.NewFlagSet("vade lean-covering", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	target := fs.String("target", "all", "covering target (all|erdos_straus|collatz)")
	esModulus := fs.Int("es-modulus", 840, "modulus for Erdős–Straus covering synthesis (>= 2)")
	collatzBits := fs.Int("collatz-bits", 10, "bit depth b for mod-2^b Collatz Terras covering synthesis (1..12)")
	verifyLean := fs.Bool("verify-lean", true, "verify generated Lean 4.37.1 covering modules and soundness gates")
	outDir := fs.String("out", "discoveries/lean_covering", "output directory for Lean modules, manifest, and report")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	tVal := strings.ToLower(strings.TrimSpace(*target))
	if tVal != "all" && tVal != "erdos_straus" && tVal != "collatz" {
		fmt.Fprintf(os.Stderr, "error: --target must be one of all|erdos_straus|collatz, got %q\n", *target)
		return 2
	}
	if *esModulus < 2 {
		fmt.Fprintln(os.Stderr, "error: --es-modulus must be >= 2")
		return 2
	}
	if *collatzBits < 1 || *collatzBits > 12 {
		fmt.Fprintln(os.Stderr, "error: --collatz-bits must be between 1 and 12")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.CoveringSynthOptions{
		Target:             tVal,
		ErdosStrausModulus: *esModulus,
		CollatzBits:        *collatzBits,
		VerifyLean:         *verifyLean,
		OutDir:             strings.TrimSpace(*outDir),
		LeanBin:            leanBin,
		LakeDir:            strings.TrimSpace(*lakeDir),
	}

	rep, err := vade.RunCoveringResearchCampaign(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running lean-covering: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:       %s\n", rep.ToolchainID)
	if rep.ErdosStraus != nil {
		es := rep.ErdosStraus
		fmt.Printf("Erdős–Straus:       %d/%d (%.4f%%) uncovered=%v lean=%v gate=%v status=%s\n",
			es.CoveredCount, es.TotalClasses, es.Density*100.0, es.UncoveredResidues,
			es.LeanVerified, es.SoundnessGatePassed, es.ConjectureStatus)
	}
	if rep.Collatz != nil {
		col := rep.Collatz
		fmt.Printf("Collatz Terras:     bits=%d %d/%d (%.4f%%, gain=%+.4f%%) max_depth=%d hard=%d lean=%v gate=%v status=%s\n",
			col.Bits, col.ContractingCount, col.TotalClasses, col.Density*100.0, col.DensityGain*100.0,
			col.MaxDepth, col.RemainingHardCount, col.LeanVerified, col.SoundnessGatePassed, col.ConjectureStatus)
	}
	fmt.Printf("Soundness & Truth:  all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Manifest JSON:      %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:    %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:            %dms\n", rep.WallTimeMs)
	return 0
}

func parseGrowSteer(raw string) (map[string]float64, error) {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return nil, nil
	}
	weights := map[string]float64{}
	for _, part := range strings.Split(raw, ",") {
		part = strings.TrimSpace(part)
		if part == "" {
			continue
		}
		kv := strings.SplitN(part, ":", 2)
		if len(kv) != 2 {
			return nil, fmt.Errorf("invalid --steer entry %q (expected key:weight)", part)
		}
		k := strings.TrimSpace(kv[0])
		if k == "" {
			return nil, fmt.Errorf("empty key in --steer entry %q", part)
		}
		v, err := strconv.ParseFloat(strings.TrimSpace(kv[1]), 64)
		if err != nil {
			return nil, fmt.Errorf("invalid weight in --steer entry %q: %w", part, err)
		}
		weights[k] = v
	}
	return weights, nil
}

func splitGrowCSV(raw string) []string {
	var out []string
	for _, part := range strings.Split(raw, ",") {
		if t := strings.TrimSpace(part); t != "" {
			out = append(out, t)
		}
	}
	return out
}

func cmdVADEGrow(args []string) int {
	fs := flag.NewFlagSet("vade grow", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	demoNoether := fs.Bool("demo-noether", false, "run full non-destructive Sprout -> Elder Noether lifecycle demo")
	action := fs.String("action", "", "action: scan|attach|observe|tick|run|plan|evaluate|status|stop|resume|graft|detach|dashboard|snapshot|rollback|fork|merge|teach")
	subject := fs.String("subject", ".", "subject directory to scan/attach/teach")
	statePath := fs.String("state", "", "path to Grow organism state JSON file")
	outDir := fs.String("out", "discoveries/grow_noether", "output directory for --demo-noether")
	steerRaw := fs.String("steer", "", "comma-separated steering weights (e.g. quality:2,reliability:1)")
	task := fs.String("task", "", "task/milestone name for --action=observe")
	score := fs.Float64("score", 0.5, "observation score in [0,1] for --action=observe")
	tagsRaw := fs.String("tags", "", "comma-separated tags for --action=observe")
	cycles := fs.Int("cycles", 5, "number of existence heartbeats for --action=run")
	command := fs.String("command", "", "optional evaluation command override for --action=evaluate")
	timeoutSec := fs.Int("timeout", 60, "command timeout in seconds for --action=evaluate")
	discardGrown := fs.Bool("discard-grown", false, "do not export grown/ layer when detaching")
	dashboardOut := fs.String("dashboard-out", "", "output HTML path for --action=dashboard (defaults next to --state)")
	label := fs.String("label", "snap", "snapshot label for --action=snapshot")
	snapshotPath := fs.String("snapshot", "", "snapshot JSON path for --action=rollback")
	childState := fs.String("child-state", "", "child state JSON path for --action=fork or --action=teach")
	otherState := fs.String("other-state", "", "other organism state JSON path for --action=merge")
	mutation := fs.Float64("mutation", 0.05, "trait mutation scale for --action=fork")
	seed := fs.Int64("seed", 42, "deterministic SHA-256 seed for --action=fork")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	printJSON := func(v any) int {
		b, err := json.MarshalIndent(v, "", "  ")
		if err != nil {
			fmt.Fprintf(os.Stderr, "error encoding JSON: %v\n", err)
			return 1
		}
		fmt.Println(string(b))
		return 0
	}

	act := strings.ToLower(strings.TrimSpace(*action))
	if *demoNoether && act == "" {
		rep, err := vade.RunNoetherGrowLifecycleDemo(strings.TrimSpace(*subject), strings.TrimSpace(*outDir))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running grow demo: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("GROW DEMO: subject=%s stage=%s files=%d lines=%d go_funcs=%d lean_decls=%d\n",
			rep.Subject, rep.StageAtAttach, rep.FileCount, rep.TotalLines, rep.GoFuncs, rep.LeanDecls)
		fmt.Printf("Lifecycle: form=%s (level %d) metamorphoses=%d growth=%.4f exp=%d walls=%d untouched=%v\n",
			rep.FinalForm, rep.FormLevel, rep.Metamorphoses, rep.GrowthPoints, rep.ExperienceCount, rep.Walls, rep.OriginalUntouched)
		fmt.Printf("Dashboard: %s\n", rep.DashboardPath)
		fmt.Printf("Report:    %s\n", filepath.Join(*outDir, "grow_demo_report.json"))
		fmt.Printf("Elapsed:   %dms\n", rep.WallTimeMs)
		return 0
	}

	if act == "" {
		if strings.TrimSpace(*statePath) != "" {
			act = "status"
		} else {
			fmt.Fprintln(os.Stderr, "error: specify --demo-noether, --action=<action>, or --state=<path>")
			return 2
		}
	}

	requireState := func() (*vade.GrowOrganism, bool) {
		sp := strings.TrimSpace(*statePath)
		if sp == "" {
			fmt.Fprintf(os.Stderr, "error: --state is required for --action=%s\n", act)
			return nil, false
		}
		org, err := vade.LoadGrowOrganism(sp)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error loading grow state %q: %v\n", sp, err)
			return nil, false
		}
		return org, true
	}

	switch act {
	case "scan":
		scan, err := vade.ScanGrowSubject(strings.TrimSpace(*subject))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error scanning subject: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(scan)
		}
		fmt.Printf("GROW SCAN: %s (%s) stage=%s score=%.3f files=%d lines=%d go_funcs=%d lean_decls=%d caps=%d gaps=%d fp=%.12s\n",
			scan.Name, scan.Kind, scan.Stage, scan.StageScore, scan.FileCount, scan.TotalLines,
			scan.GoFuncs, scan.LeanDecls, len(scan.Capabilities), len(scan.Gaps), scan.Fingerprint)
		return 0

	case "attach":
		sp := strings.TrimSpace(*statePath)
		if sp == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=attach")
			return 2
		}
		weights, err := parseGrowSteer(*steerRaw)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
		org, err := vade.AttachGrowOrganism(strings.TrimSpace(*subject), sp, weights)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error attaching grow organism: %v\n", err)
			return 1
		}
		st := org.Status()
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("ATTACHED: %s stage=%s form=%s organs=%v state=%s\n",
			st.Subject, st.StageAtAttach, st.Form, st.Organs, org.StatePath)
		return 0

	case "observe":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=observe")
			return 2
		}
		if strings.TrimSpace(*task) == "" {
			fmt.Fprintln(os.Stderr, "error: --task is required for --action=observe")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep, err := org.Observe(strings.TrimSpace(*task), *score, splitGrowCSV(*tagsRaw), nil)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error observing task: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("OBSERVE: task=%s score=%.2f success=%v grew=%v stopped=%v growth=%.4f form=%s\n",
			rep.Task, rep.Score, rep.Success, rep.Grew, rep.Stopped, rep.GrowthPoints, rep.Form)
		if rep.Metamorphosis != nil {
			fmt.Printf("METAMORPHOSIS: %s -> %s (rolled_back=%v untouched=%v)\n",
				rep.Metamorphosis.From, rep.Metamorphosis.To, rep.Metamorphosis.RolledBack, rep.Metamorphosis.SubjectUntouched)
		}
		return 0

	case "tick":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=tick")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep, err := org.Tick()
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running tick: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("TICK: gen=%d grew=%v stopped=%v target=%s %.4f->%.4f growth=%.4f\n",
			rep.Generation, rep.Grew, rep.Stopped, rep.Target, rep.From, rep.To, rep.GrowthPoints)
		return 0

	case "run":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=run")
			return 2
		}
		if *cycles < 1 {
			fmt.Fprintln(os.Stderr, "error: --cycles must be >= 1")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		reps, err := org.Run(*cycles)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running cycles: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(reps)
		}
		st := org.Status()
		fmt.Printf("RUN: cycles=%d gen=%d form=%s growth=%.4f stopped=%v\n",
			len(reps), st.Generation, st.Form, st.GrowthPoints, st.Stopped)
		return 0

	case "plan":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=plan")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep := org.Plan()
		if *asJSON {
			return printJSON(rep)
		}
		if rep.Locked {
			fmt.Printf("PLAN: locked (form=%s, needs=%s)\n", rep.Form, rep.Needs)
		} else {
			fmt.Printf("PLAN (%s): %d steps\n", rep.Form, len(rep.Steps))
			for i, step := range rep.Steps {
				fmt.Printf("  %d. %s\n", i+1, step)
			}
		}
		return 0

	case "evaluate":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=evaluate")
			return 2
		}
		if *timeoutSec <= 0 {
			fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep, err := org.Evaluate(context.Background(), strings.TrimSpace(*command), time.Duration(*timeoutSec)*time.Second)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error evaluating subject: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("EVALUATE: method=%s score=%.4f stopped=%v\n", rep.Method, rep.Score, rep.Stopped)
		return 0

	case "status":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=status")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		st := org.Status()
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("STATUS: %s (%s) stage=%s form=%s (level %d) gen=%d growth=%.4f exp=%d fitness=%.4f meta=%d stopped=%v\n",
			st.Subject, st.Kind, st.StageAtAttach, st.Form, st.FormLevel, st.Generation,
			st.GrowthPoints, st.Experience, st.Fitness, st.Metamorphoses, st.Stopped)
		return 0

	case "stop":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=stop")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		org.Stop()
		st := org.Status()
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("STOPPED: %s (stopped=%v)\n", st.Subject, st.Stopped)
		return 0

	case "resume":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=resume")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		org.Resume()
		st := org.Status()
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("RESUMED: %s (stopped=%v)\n", st.Subject, st.Stopped)
		return 0

	case "graft":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=graft")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep, err := org.Graft()
		if err != nil {
			fmt.Fprintf(os.Stderr, "error grafting grown layer: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("GRAFTED: form=%s exported=%d files\n", rep.FinalForm, len(rep.Exported))
		return 0

	case "detach":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=detach")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		rep, err := org.Detach(!*discardGrown)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error detaching grow organism: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(rep)
		}
		fmt.Printf("DETACHED: form=%s kept_grown=%v exported=%d files\n", rep.FinalForm, rep.KeptGrown, len(rep.Exported))
		return 0

	case "dashboard":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=dashboard")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		dashPath := strings.TrimSpace(*dashboardOut)
		if dashPath == "" {
			dashPath = filepath.Join(filepath.Dir(org.StatePath), "dashboard.html")
		}
		out, err := org.RenderDashboardHTML(dashPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error rendering dashboard: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(map[string]any{"dashboard_path": out, "form": org.Form().Name})
		}
		fmt.Printf("DASHBOARD: %s\n", out)
		return 0

	case "snapshot":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=snapshot")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		snap, err := org.Snapshot(strings.TrimSpace(*label))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error saving snapshot: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(map[string]any{"snapshot_path": snap, "form": org.Form().Name})
		}
		fmt.Printf("SNAPSHOT: %s\n", snap)
		return 0

	case "rollback":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=rollback")
			return 2
		}
		if strings.TrimSpace(*snapshotPath) == "" {
			fmt.Fprintln(os.Stderr, "error: --snapshot is required for --action=rollback")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		st, err := org.Rollback(strings.TrimSpace(*snapshotPath))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error rolling back snapshot: %v\n", err)
			return 1
		}
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("ROLLBACK: %s form=%s gen=%d growth=%.4f\n", st.Subject, st.Form, st.Generation, st.GrowthPoints)
		return 0

	case "fork":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=fork")
			return 2
		}
		if strings.TrimSpace(*childState) == "" {
			fmt.Fprintln(os.Stderr, "error: --child-state is required for --action=fork")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		child, err := org.Fork(strings.TrimSpace(*childState), *mutation, *seed)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error forking organism: %v\n", err)
			return 1
		}
		st := child.Status()
		if *asJSON {
			return printJSON(map[string]any{"child_state": child.StatePath, "seed": *seed, "status": st})
		}
		fmt.Printf("FORKED: child=%s seed=%d form=%s fitness=%.4f\n", child.StatePath, *seed, st.Form, st.Fitness)
		return 0

	case "merge":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=merge")
			return 2
		}
		if strings.TrimSpace(*otherState) == "" {
			fmt.Fprintln(os.Stderr, "error: --other-state is required for --action=merge")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		other, err := vade.LoadGrowOrganism(strings.TrimSpace(*otherState))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error loading other grow state %q: %v\n", *otherState, err)
			return 1
		}
		st := org.Merge(other)
		if *asJSON {
			return printJSON(st)
		}
		fmt.Printf("MERGED: %s form=%s fitness=%.4f\n", st.Subject, st.Form, st.Fitness)
		return 0

	case "teach":
		if strings.TrimSpace(*statePath) == "" {
			fmt.Fprintln(os.Stderr, "error: --state is required for --action=teach")
			return 2
		}
		if strings.TrimSpace(*childState) == "" {
			fmt.Fprintln(os.Stderr, "error: --child-state is required for --action=teach")
			return 2
		}
		org, ok := requireState()
		if !ok {
			return 1
		}
		child, err := org.Teach(strings.TrimSpace(*subject), strings.TrimSpace(*childState))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error teaching child organism: %v\n", err)
			return 1
		}
		st := child.Status()
		if *asJSON {
			return printJSON(map[string]any{"child_state": child.StatePath, "status": st})
		}
		fmt.Printf("TAUGHT: child=%s subject=%s form=%s\n", child.StatePath, st.Subject, st.Form)
		return 0

	default:
		fmt.Fprintf(os.Stderr, "error: unknown grow --action %q\n", act)
		return 2
	}
}

func cmdVADESteerFrontier(args []string) int {
	fs := flag.NewFlagSet("vade steer-frontier", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to attach Grow non-destructively")
	collatzBits := fs.Int("collatz-bits", 13, "bit depth b for extended mod-2^b Collatz Terras covering synthesis (1..16)")
	verifyLean := fs.Bool("verify-lean", true, "verify generated Lean 4.37.1 covering modules and soundness gates")
	outDir := fs.String("out", "discoveries/lean_steer", "output directory for Lean modules, Grow state/dashboard, manifest, and report")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *collatzBits < 1 || *collatzBits > 16 {
		fmt.Fprintln(os.Stderr, "error: --collatz-bits must be between 1 and 16")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.FrontierSteerOptions{
		SubjectRoot: strings.TrimSpace(*subject),
		OutDir:      strings.TrimSpace(*outDir),
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		CollatzBits: *collatzBits,
		VerifyLean:  *verifyLean,
	}

	rep, err := vade.RunGoalSteeredFrontierCampaign(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running steer-frontier: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Substrate:            decls=%d smoke=%v hash=%.12s\n",
		rep.SubstrateDeclCount, rep.SubstrateSmokePassed, rep.SubstrateManifestHash)
	if rep.ErdosStrausBase != nil {
		es := rep.ErdosStrausBase
		fmt.Printf("Erdős–Straus (840):   %d/%d (%.4f%%) lean=%v gate=%v status=%s\n",
			es.CoveredCount, es.TotalClasses, es.Density*100.0, es.LeanVerified, es.SoundnessGatePassed, es.ConjectureStatus)
	}
	if rep.ErdosStrausExtended != nil {
		ex := rep.ErdosStrausExtended
		fmt.Printf("Erdős–Straus (Ext):   %d/%d (%.4f%%, gain=%+.4f%%, hard_red=%.4f%%) lean=%v gate=%v status=%s\n",
			ex.CoveredCount, ex.ExtendedModulus, ex.Density*100.0, ex.DensityGain*100.0, ex.HardReductionPct,
			ex.LeanVerified, ex.SoundnessGatePassed, ex.ConjectureStatus)
	}
	if rep.CollatzExtended != nil {
		col := rep.CollatzExtended
		fmt.Printf("Collatz Terras (%d):   bits=%d %d/%d (%.4f%%, hard_red=%.4f%%) hard=%d max_depth=%d lean=%v gate=%v status=%s\n",
			col.Modulus, col.Bits, col.ContractingCount, col.TotalClasses, col.Density*100.0, rep.CollatzHardReductionPct,
			col.RemainingHardCount, col.MaxDepth, col.LeanVerified, col.SoundnessGatePassed, col.ConjectureStatus)
	}
	fmt.Printf("Grow Shell:           form=%s meta=%d growth=%.4f untouched=%v\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Printf("Soundness & Truth:    all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Dashboard HTML:       %s\n", rep.GrowDashboardPath)
	fmt.Printf("Manifest JSON:        %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:      %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADEPrimeTower(args []string) int {
	fs := flag.NewFlagSet("vade prime-tower", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to attach Grow non-destructively")
	primesFlag := fs.String("primes", "11,19,23,31,47,59,71,79", "comma-separated Mordell primes p ≡ 3 (mod 4) coprime to 840")
	collatzBits := fs.Int("collatz-bits", 15, "bit depth b for extended mod-2^b Collatz Terras covering synthesis (1..16)")
	verifyLean := fs.Bool("verify-lean", true, "verify generated Lean 4.37.1 covering modules and soundness gates")
	outDir := fs.String("out", "discoveries/lean_tower", "output directory for Lean modules, Grow state/dashboard, manifest, and report")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *collatzBits < 1 || *collatzBits > 16 {
		fmt.Fprintln(os.Stderr, "error: --collatz-bits must be between 1 and 16")
		return 2
	}

	var primes []int
	rawPrimes := strings.TrimSpace(*primesFlag)
	if rawPrimes != "" {
		for _, tok := range strings.Split(rawPrimes, ",") {
			tok = strings.TrimSpace(tok)
			if tok == "" {
				continue
			}
			p, err := strconv.Atoi(tok)
			if err != nil || p < 3 {
				fmt.Fprintf(os.Stderr, "error: invalid prime %q in --primes\n", tok)
				return 2
			}
			primes = append(primes, p)
		}
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.PrimeTowerOptions{
		SubjectRoot: strings.TrimSpace(*subject),
		OutDir:      strings.TrimSpace(*outDir),
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		Primes:      primes,
		CollatzBits: *collatzBits,
		VerifyLean:  *verifyLean,
	}

	rep, err := vade.RunMultiFrontierTowerCampaign(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running prime-tower: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Substrate:            decls=%d smoke=%v beal=%v odd_perfect=%v brocard=%v hash=%.12s\n",
		rep.SubstrateDeclCount, rep.SubstrateSmokePassed, rep.BealSubstrateVerified,
		rep.OddPerfectSubstrateVerified, rep.BrocardSubstrateVerified, rep.SubstrateManifestHash)
	if rep.ErdosStrausTower != nil {
		es := rep.ErdosStrausTower
		fmt.Printf("Erdős–Straus (Tower): primes=%v mod=%s density=%.5f%% (hard_red_mordell=%.4f%%, hard_red_v29=%.4f%%) lean=%v gate=%v status=%s\n",
			es.Primes, es.TotalModulusStr, es.Density*100.0, es.HardReductionVsMordellPct, es.HardReductionVsV29Pct,
			es.LeanVerified, es.SoundnessGatePassed, es.ConjectureStatus)
	}
	if rep.CollatzBits15 != nil {
		col := rep.CollatzBits15
		fmt.Printf("Collatz Terras (%d): bits=%d %d/%d (%.4f%%, hard_red_vs_b13=%.4f%%) hard=%d max_depth=%d lean=%v gate=%v status=%s\n",
			col.Modulus, col.Bits, col.ContractingCount, col.TotalClasses, col.Density*100.0, rep.CollatzHardReductionVsBits13Pct,
			col.RemainingHardCount, col.MaxDepth, col.LeanVerified, col.SoundnessGatePassed, col.ConjectureStatus)
	}
	fmt.Printf("Grow Shell:           form=%s meta=%d growth=%.4f untouched=%v\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Printf("Soundness & Truth:    all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Dashboard HTML:       %s\n", rep.GrowDashboardPath)
	fmt.Printf("Manifest JSON:        %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:      %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADELoopSync(args []string) int {
	fs := flag.NewFlagSet("vade loop-sync", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to attach Grow non-destructively")
	inDir := fs.String("in", "", "optional input Noether Loop interchange bundle directory")
	outDir := fs.String("out", "discoveries/noether_loop", "output directory for Noether Loop interchange bundle and manifest")
	generations := fs.Int("generations", 2, "number of closed-loop generations to run (>= 1)")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	timeoutSec := fs.Int("timeout", 60, "per-proof Lean verification timeout in seconds (>= 1)")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *generations < 1 {
		fmt.Fprintln(os.Stderr, "error: --generations must be >= 1")
		return 2
	}
	if *timeoutSec < 1 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be >= 1")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	opts := vade.LoopSyncOptions{
		SubjectRoot: strings.TrimSpace(*subject),
		InDir:       strings.TrimSpace(*inDir),
		OutDir:      strings.TrimSpace(*outDir),
		Generations: *generations,
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		Timeout:     time.Duration(*timeoutSec) * time.Second,
	}

	rep, err := vade.RunNoetherLoopSync(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running loop-sync: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Loop Sync:            generations=%d proved=%d refuted=%d diagnosed=%d refined_proved=%d library=%d strategies=%d decisions=%d\n",
		rep.GenerationsRun, rep.ProvedCount, rep.RefutedCount, rep.WallsDiagnosed, rep.RefinedProvedCount,
		rep.LibraryCount, rep.StrategyCount, len(rep.ComputeDecisions))
	fmt.Printf("Grow Shell:           form=%s growth=%.4f untouched=%v\n",
		rep.GrowFinalForm, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Printf("Soundness & Truth:    all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Interchange Bundle:   %s (%d files)\n", rep.BundleDir, len(rep.ExportedFiles))
	fmt.Printf("Manifest JSON:        %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADELoopKernel(args []string) int {
	fs := flag.NewFlagSet("vade loop-kernel", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	addr := fs.String("addr", "127.0.0.1:8766", "listen address (loopback only unless --allow-non-loopback)")
	origin := fs.String("origin", "https://noether-loop.apps.grok.bot", "allowed CORS origin")
	tokenFlag := fs.String("token", "", "bearer/header auth token (falls back to --token-env)")
	tokenEnv := fs.String("token-env", "NOETHER_LOOP_TOKEN", "environment variable holding auth token when --token is empty")
	allowNonLoopback := fs.Bool("allow-non-loopback", false, "explicitly allow binding to a non-loopback address")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	timeoutSec := fs.Int("timeout", 30, "per-request Lean verification timeout in seconds (>= 1)")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *timeoutSec < 1 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be >= 1")
		return 2
	}

	tok := strings.TrimSpace(*tokenFlag)
	if tok == "" {
		if envName := strings.TrimSpace(*tokenEnv); envName != "" {
			tok = strings.TrimSpace(os.Getenv(envName))
		}
	}

	cfg := vade.LoopKernelConfig{
		Addr:             strings.TrimSpace(*addr),
		AllowedOrigin:    strings.TrimSpace(*origin),
		Token:            tok,
		AllowNonLoopback: *allowNonLoopback,
		LeanBin:          strings.TrimSpace(*leanBinFlag),
		LakeDir:          strings.TrimSpace(*lakeDir),
		Timeout:          time.Duration(*timeoutSec) * time.Second,
	}

	normCfg, err := vade.ValidateLoopKernelConfig(cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	leanArg := normCfg.LeanBin
	if leanArg == "" || leanArg == "lean" {
		normCfg.LeanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		normCfg.LeanBin = p
	} else {
		normCfg.LeanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	fmt.Fprintf(os.Stderr, "Noether Loop kernel bridge listening on http://%s (origin=%s)\n",
		normCfg.Addr, normCfg.AllowedOrigin)

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()

	if err := vade.StartLoopKernelServer(ctx, normCfg); err != nil {
		fmt.Fprintf(os.Stderr, "error running loop-kernel: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADELoopFrontier(args []string) int {
	fs := flag.NewFlagSet("vade loop-frontier", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to attach Grow non-destructively")
	primesFlag := fs.String("primes", "11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,167,179,191,223,239", "comma-separated Mordell primes p ≡ 3 (mod 4) coprime to 840")
	collatzBits := fs.Int("collatz-bits", 16, "bit depth b for extended mod-2^b Collatz Terras covering synthesis (1..16)")
	verifyLean := fs.Bool("verify-lean", true, "verify generated Lean 4.37.1 covering modules and soundness gates")
	outDir := fs.String("out", "discoveries/loop_frontier", "output directory for Lean modules, Noether Loop bundle, Grow state/dashboard, manifest, and report")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *collatzBits < 1 || *collatzBits > 16 {
		fmt.Fprintln(os.Stderr, "error: --collatz-bits must be between 1 and 16")
		return 2
	}

	var primes []int
	rawPrimes := strings.TrimSpace(*primesFlag)
	if rawPrimes != "" {
		for _, tok := range strings.Split(rawPrimes, ",") {
			tok = strings.TrimSpace(tok)
			if tok == "" {
				continue
			}
			p, err := strconv.Atoi(tok)
			if err != nil || p < 3 {
				fmt.Fprintf(os.Stderr, "error: invalid prime %q in --primes\n", tok)
				return 2
			}
			primes = append(primes, p)
		}
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.LoopFrontierOptions{
		SubjectRoot: strings.TrimSpace(*subject),
		OutDir:      strings.TrimSpace(*outDir),
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		Primes:      primes,
		CollatzBits: *collatzBits,
		VerifyLean:  *verifyLean,
	}

	rep, err := vade.RunClosedLoopFrontierCampaign(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running loop-frontier: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Substrate:            decls=%d smoke=%v goldbach=%v twin=%v legendre=%v sophie_germain=%v hash=%.12s\n",
		rep.SubstrateDeclCount, rep.SubstrateSmokePassed, rep.GoldbachSubstrateVerified,
		rep.TwinPrimeSubstrateVerified, rep.LegendreSubstrateVerified, rep.SophieGermainSubstrateVerified, rep.SubstrateManifestHash)
	if rep.ErdosStrausDeepTower != nil {
		es := rep.ErdosStrausDeepTower
		fmt.Printf("Erdős–Straus (Deep):  primes=%d mod_digits=%d density=%.6f%% (hard_red_mordell=%.4f%%) lean=%v gate=%v status=%s\n",
			len(es.Primes), len(es.TotalModulusStr), es.Density*100.0, es.HardReductionVsMordellPct,
			es.LeanVerified, es.SoundnessGatePassed, es.ConjectureStatus)
	}
	if rep.CollatzBits16 != nil {
		col := rep.CollatzBits16
		fmt.Printf("Collatz Terras (%d): bits=%d %d/%d (%.4f%%, hard_red_vs_b15=%.4f%%) prefixes=%d hard=%d lean=%v gate=%v status=%s\n",
			col.Modulus, col.Bits, col.ContractingCount, col.TotalClasses, col.Density*100.0, rep.CollatzHardReductionVsBits15Pct,
			rep.CollatzPrefixCount, col.RemainingHardCount, col.LeanVerified, col.SoundnessGatePassed, col.ConjectureStatus)
	}
	fmt.Printf("Closed-Loop Bridge:   walls=%d decisions=%d exported_files=%d\n",
		len(rep.WallDiagnoses), len(rep.ComputeDecisions), len(rep.ExportedLoopFiles))
	fmt.Printf("Grow Shell:           form=%s meta=%d growth=%.4f untouched=%v\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Printf("Soundness & Truth:    all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Dashboard HTML:       %s\n", rep.GrowDashboardPath)
	fmt.Printf("Manifest JSON:        %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:      %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADETimeChamber(args []string) int {
	fs := flag.NewFlagSet("vade time-chamber", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to audit read-only")
	snapshotIn := fs.String("snapshot-in", "", "optional Time Chamber snapshot JSON to import and continue")
	snapshotOut := fs.String("snapshot-out", "", "optional output path for exported Time Chamber snapshot JSON")
	outDir := fs.String("out", "discoveries/time_chamber", "output directory for snapshot, ledger export, and reports")
	domain := fs.String("domain", "Whole Mathematics", "mathematical domain for the Time Chamber run")
	timeDilation := fs.Int("time-dilation", 365, "time dilation factor (inside days per outside day)")
	insideDays := fs.Int("inside-days", 30, "inside chamber days simulated")
	seed := fs.Int64("seed", 2026, "deterministic seed for chamber progression")
	verifyLean := fs.Bool("verify-lean", true, "run live Lean 4.37.1 verification for Proof Engineer gates")
	shadow := fs.Bool("shadow", false, "force Phase 1 shadow mode without Lean execution")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	timeoutSec := fs.Int("timeout", 90, "timeout in seconds for Lean verification calls")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *timeDilation <= 0 {
		fmt.Fprintln(os.Stderr, "error: --time-dilation must be > 0")
		return 2
	}
	if *insideDays < 0 {
		fmt.Fprintln(os.Stderr, "error: --inside-days must be >= 0")
		return 2
	}
	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean && !*shadow {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.TimeChamberOptions{
		SubjectRoot:  strings.TrimSpace(*subject),
		SnapshotIn:   strings.TrimSpace(*snapshotIn),
		SnapshotOut:  strings.TrimSpace(*snapshotOut),
		OutDir:       strings.TrimSpace(*outDir),
		Domain:       strings.TrimSpace(*domain),
		TimeDilation: *timeDilation,
		InsideDays:   *insideDays,
		Seed:         *seed,
		VerifyLean:   *verifyLean,
		Shadow:       *shadow,
		LeanBin:      leanBin,
		LakeDir:      strings.TrimSpace(*lakeDir),
		Timeout:      time.Duration(*timeoutSec) * time.Second,
	}

	rep, err := vade.RunTimeChamberGuild(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running time-chamber: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	fmt.Printf("Phase:                %s\n", rep.Phase)
	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Domain & Chamber:     %s (dilation=%dx, inside_days=%d, seed=%d)\n",
		rep.Domain, rep.TimeDilation, rep.InsideDays, rep.Seed)
	fmt.Printf("Proof Power:          %.2f -> %.2f (rank=%s, stamina=%.1f -> %.1f)\n",
		rep.ProofPowerBefore, rep.ProofPowerAfter, rep.Rank, rep.StaminaBefore, rep.StaminaAfter)
	fmt.Printf("Verification Guild (%d specialists):\n", len(rep.GuildReports))
	for _, gr := range rep.GuildReports {
		fmt.Printf("  - %-18s status=%-10s tasks=%d passed=%d rejected=%d\n",
			gr.Profession, gr.GateStatus, gr.TasksRun, gr.Passed, gr.Rejected)
	}
	fmt.Printf("Packets:              promoted=%d rejected=%d open_unsolved=%d\n",
		rep.PromotedCount, rep.RejectedCount, rep.OpenUnsolvedCount)
	fmt.Printf("Merkle-DAG Ledger:    intact=%v entries=%d tamper_detected=%v head=%.12s\n",
		rep.LedgerIntact, rep.LedgerEntries, rep.TamperCheckDetected, rep.LedgerHeadHash)
	fmt.Printf("Soundness & Safety:   subject_untouched=%v all_gates=%v open_conjecture_honesty=%v\n",
		rep.SubjectUntouched, rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Snapshot JSON:        %s\n", rep.SnapshotOutPath)
	fmt.Printf("Ledger Export JSON:   %s\n", rep.LedgerExportPath)
	fmt.Printf("Report JSON:          %s (sha256=%.12s)\n", rep.ReportJSONPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:      %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func cmdVADEChamberGateway(args []string) int {
	fs := flag.NewFlagSet("vade chamber-gateway", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	runDemo := fs.Bool("run-phase4-demo", false, "run reproducible in-process Phase 4 gateway end-to-end demo")
	addr := fs.String("addr", "127.0.0.1:8767", "listen address (loopback only unless --allow-non-loopback)")
	origin := fs.String("origin", "https://noether-time-chamber.apps.grok.bot", "allowed CORS origin")
	tokenFlag := fs.String("token", "", "bearer/header auth token (falls back to --token-env)")
	tokenEnv := fs.String("token-env", "NOETHER_CHAMBER_TOKEN", "environment variable holding auth token when --token is empty")
	allowNonLoopback := fs.Bool("allow-non-loopback", false, "explicitly allow binding to a non-loopback address")
	subject := fs.String("subject", ".", "subject directory to audit read-only")
	snapshotIn := fs.String("snapshot-in", "", "optional Time Chamber snapshot JSON to import on startup")
	outDir := fs.String("out", "discoveries/chamber_gateway", "output directory for Phase 4 demo report and snapshot")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	timeoutSec := fs.Int("timeout", 90, "timeout in seconds for Lean verification calls")
	asJSON := fs.Bool("json", false, "output structured JSON report for --run-phase4-demo")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}

	tok := strings.TrimSpace(*tokenFlag)
	if tok == "" {
		if envName := strings.TrimSpace(*tokenEnv); envName != "" {
			tok = strings.TrimSpace(os.Getenv(envName))
		}
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	var err error
	if leanArg == "" || leanArg == "lean" {
		leanBin, err = resolveLeanBin("")
	} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
		leanBin = p
	} else {
		leanBin, err = resolveLeanBin(leanArg)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	cfg := vade.ChamberGatewayConfig{
		Addr:                 strings.TrimSpace(*addr),
		AllowedOrigin:        strings.TrimSpace(*origin),
		Token:                tok,
		AllowNonLoopback:     *allowNonLoopback,
		SubjectRoot:          strings.TrimSpace(*subject),
		SnapshotPath:         strings.TrimSpace(*snapshotIn),
		OutDir:               strings.TrimSpace(*outDir),
		LeanBin:              leanBin,
		LakeDir:              strings.TrimSpace(*lakeDir),
		RequireHumanApproval: true,
		Timeout:              time.Duration(*timeoutSec) * time.Second,
	}

	if *runDemo {
		rep, err := vade.RunChamberPhase4Demo(context.Background(), cfg)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running chamber-gateway demo: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("Phase:                %s\n", rep.Phase)
		fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
		fmt.Printf("Security Gates:       health=%v edicts=%d unauth_401=%v publish_403=%v\n",
			rep.HealthOK, rep.EdictsCount, rep.UnauthBlocked401, rep.PublishApprovalBlocked403)
		fmt.Printf("Guild Dispatches:     proof=%v sorry_rejected=%v atp=%v tcb=%v nt=%v fermat_mersenne=%v sec=%v\n",
			rep.ProofEngineerPassed, rep.SorryTrapRejected, rep.ATPResearcherPassed,
			rep.TCBAuditorPassed, rep.NumberTheoristPassed, rep.FermatMersenneVerified, rep.SecurityEngineerPassed)
		fmt.Printf("Substrate:            decls=%d smoke=%v\n", rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
		fmt.Printf("Merkle-DAG Ledger:    intact=%v entries=%d tamper_detected=%v head=%.12s\n",
			rep.LedgerIntact, rep.LedgerEntries, rep.TamperCheckDetected, rep.LedgerHeadHash)
		fmt.Printf("Soundness & Safety:   subject_untouched=%v all_gates=%v open_conjecture_honesty=%v\n",
			rep.SubjectUntouched, rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
		fmt.Printf("Report JSON:          %s (sha256=%.12s)\n", rep.ReportJSONPath, rep.ManifestSHA256)
		fmt.Printf("Snapshot JSON:        %s\n", rep.SnapshotOutPath)
		fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
		return 0
	}

	if err := vade.ValidateChamberGatewayConfig(cfg); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	fmt.Fprintf(os.Stderr, "Noether Time Chamber Phase 4 gateway listening on http://%s (origin=%s, require_human_approval=true)\n",
		cfg.Addr, cfg.AllowedOrigin)

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()

	if err := vade.StartChamberGatewayServer(ctx, cfg); err != nil {
		fmt.Fprintf(os.Stderr, "error running chamber-gateway: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEGrandUnify(args []string) int {
	fs := flag.NewFlagSet("vade grand-unify", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	subject := fs.String("subject", ".", "subject directory to audit read-only")
	outDir := fs.String("out", "discoveries/grand_unify", "output directory for unified dashboard, manifest, report, and interchange bundle")
	homeDir := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	verifyLean := fs.Bool("verify-lean", true, "run live Lean 4.37.1 substrate and Time Chamber Phase 4 verification")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	timeoutSec := fs.Int("timeout", 120, "timeout in seconds for Lean verification calls")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}

	leanArg := strings.TrimSpace(*leanBinFlag)
	leanBin := leanArg
	if *verifyLean {
		var err error
		if leanArg == "" || leanArg == "lean" {
			leanBin, err = resolveLeanBin("")
		} else if p, lookErr := exec.LookPath(leanArg); lookErr == nil {
			leanBin = p
		} else {
			leanBin, err = resolveLeanBin(leanArg)
		}
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
	}

	opts := vade.GrandUnifyOptions{
		SubjectRoot: strings.TrimSpace(*subject),
		OutDir:      strings.TrimSpace(*outDir),
		LeanBin:     leanBin,
		LakeDir:     strings.TrimSpace(*lakeDir),
		LibraryHome: strings.TrimSpace(*homeDir),
		VerifyLean:  *verifyLean,
		Timeout:     time.Duration(*timeoutSec) * time.Second,
	}

	rep, err := vade.RunGrandUnifiedCampaign(context.Background(), opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running grand-unify: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	activeLib := rep.ActiveLibraryHash
	if activeLib == "" {
		activeLib = "(none)"
	}
	fmt.Printf("Toolchain ID:         %s\n", rep.ToolchainID)
	fmt.Printf("Open Frontiers:       %d/%d verified (modules=%d decls=%d smoke=%d passed=%v)\n",
		rep.FrontiersCovered, rep.FrontiersTotal, rep.SubstrateModuleCount, rep.SubstrateDeclCount,
		rep.SubstrateSmokeChecks, rep.SubstrateSmokePassed)
	fmt.Printf("Verified Library:     hash=%s modules=%d intact=%v\n",
		activeLib, rep.ActiveLibraryModules, rep.ActiveLibraryIntact)
	fmt.Printf("Time Chamber Phase 4: phase=%s promoted=%d rejected=%d 401=%v 403=%v ledger_intact=%v tamper=%v\n",
		rep.ChamberPhase, rep.ChamberPromotedCount, rep.ChamberRejectedCount,
		rep.ChamberUnauthBlocked401, rep.ChamberPublishBlocked403,
		rep.ChamberLedgerIntact, rep.ChamberTamperDetected)
	fmt.Printf("Noether Loop Bridge:  decisions=%d exported_files=%d\n",
		len(rep.LoopComputeDecisions), len(rep.LoopExportedFiles))
	fmt.Printf("Grow Shell:           form=%s meta=%d growth=%.4f untouched=%v\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Printf("Blood Compute:        %s (advisory only)\n", rep.BloodPruningClass)
	fmt.Printf("Soundness & Truth:    all_gates=%v open_conjecture_honesty=%v\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Printf("Dashboard HTML:       %s\n", rep.DashboardHTMLPath)
	fmt.Printf("Manifest JSON:        %s (sha256=%s)\n", rep.ManifestPath, rep.ManifestSHA256)
	fmt.Printf("Report Markdown:      %s\n", rep.ReportMDPath)
	fmt.Printf("Elapsed:              %dms\n", rep.WallTimeMs)
	return 0
}

func resolveDiscoveryLeanBin(leanBinFlag string) string {
	leanArg := strings.TrimSpace(leanBinFlag)
	if leanArg == "" || leanArg == "lean" {
		if p, err := exec.LookPath("lean"); err == nil {
			return p
		}
		if p, err := resolveLeanBin(""); err == nil {
			return p
		}
		return "lean"
	}
	if p, err := exec.LookPath(leanArg); err == nil {
		return p
	}
	return leanArg
}

func cmdVADEDiscoverGate(args []string) int {
	fs := flag.NewFlagSet("vade discover-gate", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	problemPath := fs.String("problem", "", "path to DiscoveryProblemSpec JSON file")
	demoAdversarial := fs.Bool("demo-adversarial", false, "run the 7-attack adversarial Acceptance Gate demo")
	replayID := fs.String("replay", "", "run ID to cold-replay from store")
	storeDir := fs.String("store", "", "discovery store directory for --replay (defaults to --out)")
	outDir := fs.String("out", "discoveries/discover_gate", "output/store directory for gate artifacts and receipt ledger")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	leanBin := resolveDiscoveryLeanBin(*leanBinFlag)

	modes := 0
	if strings.TrimSpace(*problemPath) != "" {
		modes++
	}
	if *demoAdversarial {
		modes++
	}
	if strings.TrimSpace(*replayID) != "" {
		modes++
	}
	if modes != 1 {
		fmt.Fprintln(os.Stderr, "error: specify exactly one of --problem, --demo-adversarial, or --replay")
		return 2
	}

	if *demoAdversarial {
		rep, err := vade.RunDiscoveryAdversarialDemo(context.Background(), strings.TrimSpace(*outDir), leanBin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running discover-gate --demo-adversarial: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("Discovery Gate Adversarial Demo: rejected=%d/%d false_promotions=%d positive=%d/%d lean=%v all_passed=%v\n",
				rep.AdversarialRejected, rep.AdversarialTotal, rep.FalsePromotions,
				rep.PositivePassed, rep.PositiveTotal, rep.LeanAvailable, rep.AllPassed)
			fmt.Printf("Ledger Merkle Root:              %s\n", rep.MerkleRoot)
			fmt.Printf("Store Dir:                       %s\n", rep.StoreDir)
		}
		if !rep.AllPassed {
			return 1
		}
		return 0
	}

	if strings.TrimSpace(*replayID) != "" {
		sdir := strings.TrimSpace(*storeDir)
		if sdir == "" {
			sdir = strings.TrimSpace(*outDir)
		}
		rep, err := vade.ReplayDiscoveryRun(context.Background(), sdir, strings.TrimSpace(*replayID), leanBin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error replaying run %q: %v\n", *replayID, err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
		} else {
			fmt.Printf("Discovery Gate Replay: run_id=%s original=%s replayed=%s match=%v problem_hash_ok=%v artifact_hash_ok=%v merkle_ok=%v all_ok=%v\n",
				rep.RunID, rep.OriginalVerdict, rep.ReplayedVerdict, rep.VerdictMatch,
				rep.ProblemHashOK, rep.ArtifactHashOK, rep.MerkleOK, rep.AllOK)
			fmt.Printf("Ledger Merkle Root:    %s\n", rep.MerkleRoot)
		}
		if !rep.AllOK {
			return 1
		}
		return 0
	}

	spec, err := vade.LoadDiscoveryProblemSpec(strings.TrimSpace(*problemPath))
	if err != nil {
		fmt.Fprintf(os.Stderr, "error loading problem spec: %v\n", err)
		return 1
	}
	rec, err := vade.EvaluateDiscoveryProblem(context.Background(), spec, strings.TrimSpace(*outDir), leanBin)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error evaluating problem at gate: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rec, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Discovery Gate Receipt: run_id=%s kind=%s verdict=%s promoted=%v elapsed=%dms\n",
		rec.RunID, rec.Kind, rec.Verdict, rec.Promoted, rec.ElapsedMs)
	if rec.ClaimScope != "" {
		fmt.Printf("Claim Scope:            %s\n", rec.ClaimScope)
	}
	if rec.RejectReason != "" {
		fmt.Printf("Reject Reason:          %s\n", rec.RejectReason)
	}
	fmt.Printf("Problem Hash:           %s\n", rec.ProblemHash)
	fmt.Printf("Receipt Hash:           %s\n", rec.ReceiptHash)
	return 0
}

func cmdVADEDiscoverAuto(args []string) int {
	fs := flag.NewFlagSet("vade discover-auto", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	configPath := fs.String("config", "", "path to autonomous-config.json (schema noether.autonomous-config/v1)")
	seed := fs.Int64("seed", 42, "deterministic RNG seed")
	maxRuns := fs.Int("max-runs", 16, "maximum number of runs in this session")
	maxWall := fs.Float64("max-wall", 120, "maximum wall-clock seconds in this session")
	stopFile := fs.String("stop-file", "", "path to STOP sentinel file checked every cycle")
	outDir := fs.String("out", "discoveries/discover_auto", "output directory for state, store, session-report.json, and session-summary.txt")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	asJSON := fs.Bool("json", false, "output structured JSON session report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	explicit := make(map[string]bool)
	fs.Visit(func(f *flag.Flag) {
		explicit[f.Name] = true
	})

	cfg := vade.DefaultAutonomousDiscoveryConfig(strings.TrimSpace(*outDir))
	if strings.TrimSpace(*configPath) != "" {
		loaded, err := vade.LoadAutonomousDiscoveryConfig(strings.TrimSpace(*configPath))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error loading autonomous config: %v\n", err)
			return 2
		}
		cfg = loaded
	}

	if explicit["seed"] {
		cfg.Seed = *seed
	}
	if explicit["max-runs"] {
		cfg.MaxRuns = *maxRuns
	}
	if explicit["max-wall"] {
		cfg.MaxWallSeconds = *maxWall
	}
	if explicit["stop-file"] {
		cfg.StopFile = strings.TrimSpace(*stopFile)
	}
	if explicit["out"] || strings.TrimSpace(cfg.StateDir) == "" {
		cfg.StateDir = strings.TrimSpace(*outDir)
		cfg.StoreDir = filepath.Join(cfg.StateDir, "store")
	}
	if explicit["lean-bin"] || strings.TrimSpace(cfg.LeanBin) == "" || strings.TrimSpace(cfg.LeanBin) == "lean" {
		cfg.LeanBin = resolveDiscoveryLeanBin(*leanBinFlag)
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()

	rep, err := vade.RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running discover-auto: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	if summaryBytes, rerr := os.ReadFile(rep.SummaryPath); rerr == nil {
		fmt.Print(string(summaryBytes))
	} else {
		fmt.Printf("Noether Discovery autonomous session %s: state=%s runs=%d false_promotions=%d merkle=%s\n",
			rep.SessionID, rep.State, rep.Runs, rep.FalsePromotions, rep.LedgerMerkleRoot)
	}
	return 0
}

func cmdVADEDiscoverFrontier(args []string) int {
	fs := flag.NewFlagSet("vade discover-frontier", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	seed := fs.Int64("seed", 42, "deterministic RNG seed")
	maxRuns := fs.Int("max-runs", 12, "maximum number of frontier discovery runs")
	maxWall := fs.Float64("max-wall", 120, "maximum wall-clock seconds for the session")
	stopFile := fs.String("stop-file", "", "optional STOP sentinel file checked every cycle")
	verifyLean := fs.Bool("verify-lean", true, "verify generated Lean 4 modules, theorems, and substrate smoke")
	outDir := fs.String("out", "discoveries/discover_frontier", "output directory for store, tower30, report, and summary")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned Lean 4 Lake substrate directory")
	asJSON := fs.Bool("json", false, "output structured JSON report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	leanBin := strings.TrimSpace(*leanBinFlag)
	if *verifyLean {
		leanBin = resolveDiscoveryLeanBin(leanBin)
	}

	opts := vade.FrontierDiscoveryOptions{
		Seed:           *seed,
		MaxRuns:        *maxRuns,
		MaxWallSeconds: *maxWall,
		StopFile:       strings.TrimSpace(*stopFile),
		VerifyLean:     *verifyLean,
		OutDir:         strings.TrimSpace(*outDir),
		LeanBin:        leanBin,
		LakeDir:        strings.TrimSpace(*lakeDir),
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()

	rep, err := vade.RunFrontierDiscoverySession(ctx, opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running discover-frontier: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	if summaryBytes, rerr := os.ReadFile(rep.SummaryPath); rerr == nil {
		fmt.Print(string(summaryBytes))
	} else {
		fmt.Printf("Noether Frontier Discovery %s: runs=%d false_promotions=%d adv_blocked=%d merkle=%s\n",
			rep.SessionID, rep.Runs, rep.FalsePromotions, rep.AdversarialBlocked, rep.LedgerMerkleRoot)
	}
	return 0
}

func cmdVADELibPromote(args []string) int {
	fs := flag.NewFlagSet("vade lib-promote", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	moduleName := fs.String("module", "", "Lean module name under NoetherLib (required, e.g. HelperA)")
	filePath := fs.String("file", "", "path to Lean 4 module source file")
	sourceInline := fs.String("source", "", "inline Lean 4 module source")
	receiptRef := fs.String("receipt", "", "optional discovery receipt reference")
	domain := fs.String("domain", "number_theory", "mathematical domain label")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	requireApproval := fs.Bool("require-approval", false, "require explicit human approval before activating")
	humanApproved := fs.Bool("human-approved", false, "mark promotion as explicitly human-approved for activation")
	timeoutSec := fs.Int("timeout", 90, "timeout in seconds for cold Lean 4 verification")
	asJSON := fs.Bool("json", false, "output structured JSON result")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}
	mod := strings.TrimSpace(*moduleName)
	if mod == "" {
		fmt.Fprintln(os.Stderr, "error: --module is required")
		return 2
	}
	fpath := strings.TrimSpace(*filePath)
	src := *sourceInline
	if (fpath == "" && strings.TrimSpace(src) == "") || (fpath != "" && strings.TrimSpace(src) != "") {
		fmt.Fprintln(os.Stderr, "error: specify exactly one of --file or --source")
		return 2
	}
	if fpath != "" {
		raw, err := os.ReadFile(fpath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading module file %q: %v\n", fpath, err)
			return 1
		}
		src = string(raw)
	}

	leanBin := resolveDiscoveryLeanBin(*leanBinFlag)
	spec := vade.LibraryModuleSpec{
		Name:       mod,
		Source:     src,
		ReceiptRef: strings.TrimSpace(*receiptRef),
		Domain:     strings.TrimSpace(*domain),
	}
	opts := vade.LibraryPromoteOptions{
		LeanBin:              leanBin,
		LakeDir:              strings.TrimSpace(*lakeDir),
		RequireHumanApproval: *requireApproval,
		HumanApproved:        *humanApproved,
		Timeout:              time.Duration(*timeoutSec) * time.Second,
	}

	res, err := vade.PromoteLibraryModule(context.Background(), strings.TrimSpace(*home), spec, opts)
	if *asJSON {
		if res != nil {
			b, _ := json.MarshalIndent(res, "", "  ")
			fmt.Println(string(b))
		} else if err != nil {
			fmt.Fprintf(os.Stderr, "error promoting library module: %v\n", err)
		}
		if err != nil {
			return 1
		}
		return 0
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error promoting library module %s: %v\n", mod, err)
		return 1
	}

	fmt.Printf("Module:               %s\n", res.ModuleName)
	fmt.Printf("Promoted / Activated: promoted=%v activated=%v approval_required=%v\n",
		res.Promoted, res.Activated, res.ApprovalRequired)
	fmt.Printf("Library Hash:         %s\n", res.LibraryHash)
	if res.ParentHash != "" {
		fmt.Printf("Parent Hash:          %s\n", res.ParentHash)
	}
	fmt.Printf("Axioms:               %v\n", res.Axioms)
	fmt.Printf("Lean Toolchain:       %s\n", res.LeanToolchain)
	fmt.Printf("Version Dir:          %s\n", res.VersionDir)
	fmt.Printf("Elapsed:              %dms\n", res.ElapsedMs)
	return 0
}

func cmdVADELibStatus(args []string) int {
	fs := flag.NewFlagSet("vade lib-status", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	verify := fs.Bool("verify", true, "verify cryptographic hashes of active version and provenance ledger (fail closed)")
	asJSON := fs.Bool("json", false, "output structured JSON status report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	var (
		rep *vade.LibraryStatusReport
		err error
	)
	if *verify {
		rep, err = vade.VerifyActiveLibrary(strings.TrimSpace(*home))
	} else {
		rep = vade.InspectVerifiedLibrary(strings.TrimSpace(*home))
	}

	if *asJSON {
		if rep != nil {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
		} else if err != nil {
			fmt.Fprintf(os.Stderr, "error checking library status: %v\n", err)
		}
		if *verify && (err != nil || rep == nil || !rep.Intact || !rep.LedgerIntact) {
			return 1
		}
		return 0
	}

	if rep != nil {
		active := rep.ActiveLibraryHash
		if active == "" {
			active = "(none)"
		}
		fmt.Printf("Library Root:         %s\n", rep.LibraryRoot)
		fmt.Printf("Initialized:          %v\n", rep.Initialized)
		fmt.Printf("Active Library Hash:  %s\n", active)
		if rep.ParentHash != "" {
			fmt.Printf("Parent Hash:          %s\n", rep.ParentHash)
		}
		fmt.Printf("Modules:              %d (%s)\n", rep.ModuleCount, strings.Join(rep.ModuleNames, ", "))
		fmt.Printf("Integrity:            intact=%v ledger_intact=%v ledger_entries=%d\n",
			rep.Intact, rep.LedgerIntact, rep.LedgerEntries)
		if rep.Error != "" {
			fmt.Fprintf(os.Stderr, "error: %s\n", rep.Error)
		}
	}
	if *verify && (err != nil || rep == nil || !rep.Intact || !rep.LedgerIntact) {
		if err != nil && (rep == nil || rep.Error == "") {
			fmt.Fprintf(os.Stderr, "error verifying active library: %v\n", err)
		}
		return 1
	}
	return 0
}

func cmdVADELibRollback(args []string) int {
	fs := flag.NewFlagSet("vade lib-rollback", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	toHash := fs.String("to", "", "target immutable library hash to roll back to (required)")
	asJSON := fs.Bool("json", false, "output structured JSON status report")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	target := strings.TrimSpace(*toHash)
	if target == "" {
		fmt.Fprintln(os.Stderr, "error: --to=<library-hash> is required")
		return 2
	}

	rep, err := vade.RollbackVerifiedLibrary(strings.TrimSpace(*home), target)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error rolling back verified library: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Rolled Back To:       %s\n", rep.ActiveLibraryHash)
	fmt.Printf("Modules:              %d (%s)\n", rep.ModuleCount, strings.Join(rep.ModuleNames, ", "))
	fmt.Printf("Integrity:            intact=%v ledger_intact=%v ledger_entries=%d\n",
		rep.Intact, rep.LedgerIntact, rep.LedgerEntries)
	return 0
}

func cmdVADELibLock(args []string) int {
	fs := flag.NewFlagSet("vade lib-lock", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	outPath := fs.String("out", "library.lock.json", "output path for reproducible library release lock JSON")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory (used for baseline lock when uninitialized)")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	asJSON := fs.Bool("json", false, "output structured JSON release lock")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	resolvedHome := strings.TrimSpace(*home)
	status, err := vade.VerifyActiveLibrary(resolvedHome)
	if err != nil || !status.Intact || !status.LedgerIntact {
		if err == nil {
			err = errors.New("active library failed integrity verification")
		}
		fmt.Fprintf(os.Stderr, "error exporting release lock: %v\n", err)
		return 1
	}

	out := strings.TrimSpace(*outPath)
	var lock *vade.LibraryReleaseLock
	if status.Initialized {
		lock, err = vade.ExportLibraryReleaseLock(resolvedHome, out)
	} else {
		lock, err = vade.BuildBaselineReleaseLock(strings.TrimSpace(*lakeDir), resolveDiscoveryLeanBin(*leanBinFlag))
		if err == nil && out != "" {
			err = vade.WriteLibraryReleaseLock(lock, out)
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error writing release lock: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(lock, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	active := lock.ActiveLibraryHash
	if active == "" {
		active = "(baseline)"
	}
	fmt.Printf("Active Library Hash:  %s\n", active)
	fmt.Printf("Lean Toolchain:       %s\n", lock.LeanToolchain)
	fmt.Printf("Substrate Manifest:   %s\n", lock.SubstrateManifestHash)
	fmt.Printf("Lock SHA-256:         %s\n", lock.LockSHA256)
	fmt.Printf("Written To:           %s\n", out)
	return 0
}

func cmdVADERadar(args []string) int {
	fs := flag.NewFlagSet("vade radar", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "override runtime Noether home directory (defaults to NOETHER_HOME or ~/.noether)")
	runDemo := fs.Bool("run-compound-demo", false, "run end-to-end OTLP-traced discovery-to-library compounding demo (requires Lean 4)")
	outDir := fs.String("out", "discoveries/radar", "output directory for OTLP traces, metrics, and radar digest artifacts")
	leanBinFlag := fs.String("lean-bin", "lean", "path to Lean 4 binary")
	lakeDir := fs.String("lake-dir", "substrate", "pinned Lake substrate directory")
	otlpEndpoint := fs.String("otlp-endpoint", "", "optional OTLP/HTTP traces endpoint URL")
	seed := fs.Int64("seed", 42, "deterministic W3C trace/span seed (0 for crypto/rand)")
	timeoutSec := fs.Int("timeout", 90, "Lean verification timeout in seconds")
	asJSON := fs.Bool("json", false, "output structured JSON radar digest")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *timeoutSec <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}

	resolvedHome := strings.TrimSpace(*home)
	resolvedOut := strings.TrimSpace(*outDir)
	resolvedLake := strings.TrimSpace(*lakeDir)
	resolvedEndpoint := strings.TrimSpace(*otlpEndpoint)
	bearerToken := strings.TrimSpace(os.Getenv("OTEL_EXPORTER_OTLP_BEARER_TOKEN"))

	var (
		digest *vade.ResearchRadarDigest
		err    error
	)
	if *runDemo {
		opts := vade.ResearchRadarOptions{
			Home:            resolvedHome,
			OutDir:          resolvedOut,
			LeanBin:         resolveDiscoveryLeanBin(*leanBinFlag),
			LakeDir:         resolvedLake,
			OTLPEndpoint:    resolvedEndpoint,
			OTLPBearerToken: bearerToken,
			Seed:            *seed,
			Timeout:         time.Duration(*timeoutSec) * time.Second,
		}
		digest, err = vade.RunTracedCompoundingRadarDemo(context.Background(), opts)
	} else {
		tracer := vade.NewAgentTelemetryTracer(vade.OTLPDefaultServiceName, vade.OTLPDefaultVersion, *seed)
		span := tracer.StartSpan("", "radar.readonly", map[string]any{
			"noether.mode": "readonly",
			"out_dir":      resolvedOut,
		})
		span.End(true, "INSPECTED", nil)
		digest, err = vade.GenerateResearchRadarDigest(resolvedHome, resolvedOut, tracer, nil, resolvedLake)
		if err == nil && resolvedEndpoint != "" {
			err = tracer.PostOTLPTraces(context.Background(), resolvedEndpoint, bearerToken)
		}
	}

	if err != nil {
		fmt.Fprintf(os.Stderr, "error running vade radar: %v\n", err)
		return 1
	}

	if *asJSON {
		b, _ := json.MarshalIndent(digest, "", "  ")
		fmt.Println(string(b))
		return 0
	}

	active := digest.ActiveLibraryHash
	if active == "" {
		active = "(uninitialized)"
	}
	fmt.Printf("Trace ID:             %s\n", digest.TraceID)
	fmt.Printf("Active Library Hash:  %s (modules=%d intact=%v)\n", active, digest.ActiveLibraryModules, digest.ActiveLibraryIntact)
	fmt.Printf("Substrate Manifest:   %s (modules=%d decls=%d)\n", digest.SubstrateManifestHash, digest.SubstrateModuleCount, digest.SubstrateDeclCount)
	fmt.Printf("Signals:              wins=%d blocked=%d false_promotions=%d spans=%d alerts=%d\n",
		digest.VerifiedWins, digest.BlockedTraps, digest.FalsePromotions, digest.SpanCount, len(digest.Alerts))
	fmt.Printf("Open Conjectures:     honesty=%v (12/12 OPEN_UNSOLVED)\n", digest.OpenConjectureHonesty)
	fmt.Printf("Digest SHA-256:       %s\n", digest.DigestSHA256)
	fmt.Printf("Artifacts:            %s | %s | %s | %s\n",
		digest.TracesPath, digest.MetricsPath, digest.DigestJSONPath, digest.DigestMDPath)
	return 0
}

func cmdVADEIngest(args []string) int {
	fs := flag.NewFlagSet("vade ingest", flag.ContinueOnError)
	rawURL := fs.String("url", "", "allowlisted public URL to ingest")
	kind := fs.String("kind", "arxiv", "source parser kind (arxiv|mathoverflow|zulip|github|web)")
	home := fs.String("home", "", "NOETHER_HOME override")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*rawURL) == "" {
		fmt.Fprintln(os.Stderr, "error: --url is required")
		return 2
	}
	ing, err := vade.NewLiteratureIngestor(vade.IngestOptions{Home: *home})
	if err != nil {
		fmt.Fprintf(os.Stderr, "error initializing ingestor: %v\n", err)
		return 1
	}
	items, fromCache, err := ing.Ingest(context.Background(), *rawURL, *kind)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error ingesting URL: %v\n", err)
		return 1
	}
	unique, dups := vade.DeduplicateExternalItems(items)
	ranked := vade.RankExternalItems(unique, nil)
	out := map[string]any{
		"from_cache": fromCache,
		"ingested":   len(items),
		"unique":     len(unique),
		"duplicates": dups,
		"items":      ranked,
	}
	if *asJSON {
		b, _ := json.MarshalIndent(out, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Ingested %d item(s) (from_cache=%v, unique=%d, dups=%d) — all QUARANTINED / EXTERNAL_UNVERIFIED\n",
		len(items), fromCache, len(unique), len(dups))
	return 0
}

func cmdVADEBeamSearch(args []string) int {
	fs := flag.NewFlagSet("vade beam-search", flag.ContinueOnError)
	frontier := fs.Bool("frontier", false, "run real Erdos-Straus p=101,109,113 compounding frontier beam")
	gateKind := fs.String("gate", "poly", "verifier gate (poly|lean)")
	goalsStr := fs.String("goals", "", "comma-separated goal IDs")
	beamWidth := fs.Int("beam-width", 3, "beam width per level")
	home := fs.String("home", "", "NOETHER_HOME override")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	goals := make([]string, 0)
	if strings.TrimSpace(*goalsStr) != "" {
		for _, g := range strings.Split(*goalsStr, ",") {
			g = strings.TrimSpace(g)
			if g != "" {
				goals = append(goals, g)
			}
		}
	}
	if *frontier {
		tracer := vade.NewAgentTelemetryTracer("noether", "41.0.0", 41)
		rep, err := vade.RunFrontierCompoundingBeam(context.Background(), *home, *leanBin, *lakeDir, goals, tracer)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error running frontier beam search: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(rep, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("FrontierBeam [%s/lean]: tried=%d kept=%d killed=%d kill_rate=%.4f chain_depth=%d\n",
			rep.ProposerLabel, rep.Tried, rep.Kept, rep.Killed, rep.KillRate, rep.ChainDepth)
		return 0
	}
	if len(goals) == 0 {
		goals = vade.DefaultChainGoals()
	}
	var gate vade.BeamGate
	switch strings.ToLower(strings.TrimSpace(*gateKind)) {
	case "poly":
		gate = vade.ExactPolyIdentityGate{}
	case "lean":
		gate = vade.LeanKernelBeamGate{
			Home:    vade.ResolveNoetherHome(*home),
			LeanBin: *leanBin,
			LakeDir: *lakeDir,
		}
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --gate %q (expected poly|lean)\n", *gateKind)
		return 2
	}
	rep, err := vade.RunGatedBeamSearch(
		context.Background(),
		vade.DeterministicChainProposer{},
		gate,
		vade.BeamSearchOptions{Goals: goals, BeamWidth: *beamWidth},
	)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error running beam search: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("BeamSearch [%s/%s]: tried=%d kept=%d killed=%d kill_rate=%.4f chain_depth=%d\n",
		rep.ProposerLabel, *gateKind, rep.Tried, rep.Kept, rep.Killed, rep.KillRate, rep.ChainDepth)
	return 0
}

func cmdVADELibBranch(args []string) int {
	fs := flag.NewFlagSet("vade lib-branch", flag.ContinueOnError)
	action := fs.String("action", "verify", "action (init|verify|gc-plan|gc-apply|lock)")
	keepLast := fs.Int("keep-last", 3, "keep last N snapshots on GC")
	home := fs.String("home", "", "NOETHER_HOME override")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	dag, err := vade.InitBranchDAG(*home)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error opening branch DAG: %v\n", err)
		return 1
	}
	var out any
	switch *action {
	case "init":
		out = map[string]any{"root": dag.Root(), "status": "initialized"}
	case "verify":
		out = dag.VerifyBranchDAG(false)
	case "gc-plan":
		out = dag.PlanBranchGC(*keepLast)
	case "gc-apply":
		p, gcErr := dag.ApplyBranchGC(*keepLast)
		if gcErr != nil {
			fmt.Fprintf(os.Stderr, "error applying GC: %v\n", gcErr)
			return 1
		}
		out = p
	case "lock":
		out = dag.Lockfile()
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --action %q\n", *action)
		return 2
	}
	if *asJSON {
		b, _ := json.MarshalIndent(out, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	b, _ := json.MarshalIndent(out, "", "  ")
	fmt.Println(string(b))
	return 0
}

func cmdVADEChamberUI(args []string) int {
	fs := flag.NewFlagSet("vade chamber-ui", flag.ContinueOnError)
	addr := fs.String("addr", "127.0.0.1:8765", "listen address (loopback default)")
	home := fs.String("home", "", "NOETHER_HOME override")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	fmt.Fprintf(os.Stderr, "Noether v40.0 Time Chamber UI + collector on http://%s/ (Ctrl-C to stop)\n", *addr)
	if err := vade.StartChamberUIServer(ctx, *home, *addr); err != nil {
		fmt.Fprintf(os.Stderr, "chamber-ui error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEUncoveredDemo(args []string) int {
	fs := flag.NewFlagSet("vade uncovered-demo", flag.ContinueOnError)
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/uncovered", "output directory for uncovered-report.json")
	useLean := fs.Bool("use-lean", true, "also run Lean 4 kernel beam gate when lean is available")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	resolvedHome := vade.ResolveNoetherHome(*home)
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		fmt.Fprintf(os.Stderr, "error creating out dir: %v\n", err)
		return 1
	}

	// 1. Offline ingestion fixture -> quarantine refusal -> promoted only after gate.
	ing, err := vade.NewLiteratureIngestor(vade.IngestOptions{
		Home: resolvedHome,
		Fetcher: func(_ context.Context, _ string) ([]byte, int, error) {
			return []byte(`<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>demo:1</id><title>Goldbach Modular Lemma</title><summary>Offline fixture for quarantine gate demo.</summary></entry></feed>`), 200, nil
		},
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "ingest init error: %v\n", err)
		return 1
	}
	ingItems, _, err := ing.Ingest(context.Background(), vade.ArxivLiveSampleURL, "arxiv")
	if err != nil || len(ingItems) == 0 {
		fmt.Fprintf(os.Stderr, "ingest fixture error: %v\n", err)
		return 1
	}
	refusedWithoutHuman := ing.Store().PromoteQuarantinedItem(ingItems[0].ID, true, false, "demo") != nil

	// 2. Beam search (exact rational polynomial gate + optional live Lean 4 gate).
	polyRep, err := vade.RunGatedBeamSearch(
		context.Background(),
		vade.DeterministicChainProposer{},
		vade.ExactPolyIdentityGate{},
		vade.BeamSearchOptions{Goals: vade.DefaultChainGoals(), BeamWidth: 3},
	)
	if err != nil {
		fmt.Fprintf(os.Stderr, "beam-search poly error: %v\n", err)
		return 1
	}
	var leanBeamSummary map[string]any
	if *useLean {
		if resolvedLean, lErr := exec.LookPath(*leanBin); lErr == nil {
			leanRep, err := vade.RunGatedBeamSearch(
				context.Background(),
				vade.DeterministicChainProposer{},
				vade.LeanKernelBeamGate{Home: resolvedHome, LeanBin: resolvedLean, LakeDir: *lakeDir},
				vade.BeamSearchOptions{Goals: []string{"chain1", "chain2"}, BeamWidth: 2},
			)
			if err != nil {
				fmt.Fprintf(os.Stderr, "beam-search lean error: %v\n", err)
				return 1
			}
			leanBeamSummary = map[string]any{
				"ran":         true,
				"tried":       leanRep.Tried,
				"kept":        leanRep.Kept,
				"killed":      leanRep.Killed,
				"chain_depth": leanRep.ChainDepth,
			}
		} else {
			leanBeamSummary = map[string]any{"ran": false, "reason": "lean not in PATH"}
		}
	} else {
		leanBeamSummary = map[string]any{"ran": false, "reason": "disabled via --use-lean=false"}
	}

	// 3. OTLP protobuf/gRPC round-trip + alert lifecycle.
	sp := vade.OTLPWireSpan{TraceID: "0102030405060708090a0b0c0d0e0f10", SpanID: "0102030405060708", Name: "uncovered.demo", Service: "noether", StartNS: 1_000_000_000, EndNS: 1_050_000_000, StatusCode: vade.OTLPSpanStatusError}
	pb, _ := vade.EncodeOTLPWireSpan(sp)
	_, pbErr := vade.DecodeGRPCFrames(vade.EncodeGRPCFrame(pb))
	alerts, _ := vade.OpenAlertLifecycleStore(resolvedHome)
	_ = alerts.AddRule(vade.AlertRuleDef{Name: "demo_err", Kind: "error_rate_window", Service: "noether", Threshold: 0.5, MinSpans: 1, WindowNS: 10_000_000_000})
	evalFire, _ := alerts.Evaluate([]vade.OTLPWireSpan{sp}, 1_100_000_000)

	// 4. Library Branch DAG (clean merge + conflict + GC dry-run + auto-git OFF).
	dag, err := vade.InitBranchDAG(resolvedHome)
	if err != nil {
		fmt.Fprintf(os.Stderr, "dag init error: %v\n", err)
		return 1
	}
	base, _ := dag.CommitBranchSnapshot(map[string]string{"add_zero": "n+0=n"}, nil, "main", "base")
	_ = dag.SetCurrent(base)
	_, _ = dag.ForkBranch("side", base, "")
	ours, _ := dag.CommitBranchSnapshot(map[string]string{"add_zero": "ours"}, []string{base}, "main", "ours")
	theirs, _ := dag.CommitBranchSnapshot(map[string]string{"add_zero": "theirs"}, []string{base}, "side", "theirs")
	conflictRes, _ := dag.ThreeWayMerge(ours, theirs, "main", nil)
	autoGit := vade.OptionalAutoGitCommit(resolvedHome, dag.Lockfile(), false, "demo")
	dagOK := dag.VerifyBranchDAG(true).OK

	// 5. Epistemic honesty registry.
	reg := vade.NewConjectureRegistry()
	report := map[string]any{
		"schema":                  "noether.uncovered-demo/v1",
		"version":                 "40.0.0",
		"ingestion":               map[string]any{"quarantined": len(ingItems), "refused_without_human": refusedWithoutHuman, "label": vade.ExternalUnverifiedLabel},
		"beam_search_poly":        map[string]any{"proposer_label": polyRep.ProposerLabel, "tried": polyRep.Tried, "kept": polyRep.Kept, "killed": polyRep.Killed, "kill_rate": polyRep.KillRate, "chain_depth": polyRep.ChainDepth},
		"beam_search_lean":        leanBeamSummary,
		"observability":           map[string]any{"grpc_protobuf_ok": pbErr == nil, "alerts_fired": len(evalFire.Fired), "label": vade.ObservationalOnlyLabel},
		"library_ops":             map[string]any{"conflict_detected": !conflictRes.Merged && len(conflictRes.Conflicts) == 1, "auto_git": autoGit.Status, "dag_integrity_ok": dagOK},
		"open_conjecture_honesty": reg.AllOpenUnsolved(),
		"open_conjecture_count":   len(reg.StatusMap()),
	}
	reportPath := filepath.Join(*outDir, "uncovered-report.json")
	data, _ := json.MarshalIndent(report, "", "  ")
	if err := os.WriteFile(reportPath, append(data, '\n'), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "write report error: %v\n", err)
		return 1
	}
	if *asJSON {
		fmt.Println(string(data))
		return 0
	}
	fmt.Printf("Noether v40.0 Uncovered Stack Demo: report=%s honesty=%v (12/12 OPEN_UNSOLVED)\n", reportPath, reg.AllOpenUnsolved())
	return 0
}

func cmdVADEUnifyLoop(args []string) int {
	fs := flag.NewFlagSet("vade unify-loop", flag.ContinueOnError)
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/unify_loop", "output directory for unify-loop-report.json")
	useLean := fs.Bool("use-lean", true, "run live Lean 4.37.1 frontier compounding & kernel-gated merge when lean is available")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	resolvedHome := vade.ResolveNoetherHome(*home)
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		fmt.Fprintf(os.Stderr, "error creating out dir: %v\n", err)
		return 1
	}

	ctx := context.Background()
	tracer := vade.NewAgentTelemetryTracer("noether", "41.0.0", 65)

	// 1. Offline ingestion fixture -> quarantine gate.
	ing, err := vade.NewLiteratureIngestor(vade.IngestOptions{
		Home: resolvedHome,
		Fetcher: func(_ context.Context, _ string) ([]byte, int, error) {
			return []byte(`<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>v41:1</id><title>Mordell p mod 4 Frontier</title><summary>Offline fixture for unified v41.0 loop.</summary></entry></feed>`), 200, nil
		},
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "ingest init error: %v\n", err)
		return 1
	}
	ingItems, _, err := ing.Ingest(ctx, vade.ArxivLiveSampleURL, "arxiv")
	if err != nil || len(ingItems) == 0 {
		fmt.Fprintf(os.Stderr, "ingest error: %v\n", err)
		return 1
	}
	refusedWithoutHuman := ing.Store().PromoteQuarantinedItem(ingItems[0].ID, true, false, "unify") != nil

	// 2. Frontier beam + kernel-gated branch merge (when Lean 4 is available and enabled).
	frontierSummary := map[string]any{"ran": false}
	activeLibraryHash := ""
	if *useLean {
		if resolvedLean, lErr := exec.LookPath(*leanBin); lErr == nil {
			beamRep, err := vade.RunFrontierCompoundingBeam(ctx, resolvedHome, resolvedLean, *lakeDir, []string{"frontier_es101", "frontier_es109_chain"}, tracer)
			if err != nil {
				fmt.Fprintf(os.Stderr, "frontier beam error: %v\n", err)
				return 1
			}
			dag, err := vade.InitBranchDAG(resolvedHome)
			if err != nil {
				fmt.Fprintf(os.Stderr, "dag init error: %v\n", err)
				return 1
			}
			baseHash, err := vade.SyncVerifiedLibraryToDAG(resolvedHome, dag, "main", "sync p=101,109")
			if err != nil {
				fmt.Fprintf(os.Stderr, "dag sync error: %v\n", err)
				return 1
			}
			baseSnap, _ := dag.GetSnapshot(baseHash)
			branchSnap := make(map[string]string, len(baseSnap)+1)
			for k, v := range baseSnap {
				branchSnap[k] = v
			}
			branchSnap["FrontierESMod113"] = vade.FrontierESMod113Source()
			theirsHash, _ := dag.CommitBranchSnapshot(branchSnap, []string{baseHash}, "feat-113", "add p=113")
			mergeRes, err := vade.KernelGatedThreeWayMerge(ctx, resolvedHome, dag, baseHash, theirsHash, "main", nil, vade.LibraryPromoteOptions{
				LeanBin: resolvedLean,
				LakeDir: *lakeDir,
			})
			if err != nil {
				fmt.Fprintf(os.Stderr, "kernel-gated merge error: %v\n", err)
				return 1
			}
			activeLibraryHash = mergeRes.ActiveLibraryHash
			frontierSummary = map[string]any{
				"ran":                 true,
				"beam_tried":          beamRep.Tried,
				"beam_kept":           beamRep.Kept,
				"beam_killed":         beamRep.Killed,
				"beam_chain_depth":    beamRep.ChainDepth,
				"merged_modules":      mergeRes.PromotedModules,
				"active_library_hash": activeLibraryHash,
			}
		} else {
			frontierSummary["reason"] = "lean not in PATH"
		}
	} else {
		frontierSummary["reason"] = "disabled via --use-lean=false"
	}

	// 3. Unified telemetry bridge + library-driven chamber-ui refresh.
	srv, err := vade.NewChamberUIServer(resolvedHome)
	if err != nil {
		fmt.Fprintf(os.Stderr, "chamber-ui init error: %v\n", err)
		return 1
	}
	streamedSpans := vade.StreamTracerToChamber(tracer, srv)
	graphModules, err := vade.RefreshChamberFromLibrary(srv, resolvedHome, *lakeDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "chamber refresh error: %v\n", err)
		return 1
	}

	reg := vade.NewConjectureRegistry()
	report := map[string]any{
		"schema":                  "noether.unify-loop/v1",
		"version":                 "41.0.0",
		"quarantine_refused_bare": refusedWithoutHuman,
		"frontier_compounding":    frontierSummary,
		"chamber_streamed_spans":  streamedSpans,
		"chamber_graph_modules":   graphModules,
		"active_library_hash":     activeLibraryHash,
		"open_conjecture_count":   len(reg.StatusMap()),
		"open_conjecture_honesty": reg.AllOpenUnsolved(),
	}
	reportPath := filepath.Join(*outDir, "unify-loop-report.json")
	data, _ := json.MarshalIndent(report, "", "  ")
	if err := os.WriteFile(reportPath, append(data, '\n'), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "write report error: %v\n", err)
		return 1
	}
	if *asJSON {
		fmt.Println(string(data))
		return 0
	}
	fmt.Printf("Noether v41.0 Unified Loop: report=%s graph_modules=%d spans=%d honesty=%v (12/12 OPEN_UNSOLVED)\n",
		reportPath, graphModules, streamedSpans, reg.AllOpenUnsolved())
	return 0
}

func cmdVADEEvalProposer(args []string) int {
	fs := flag.NewFlagSet("vade eval-proposer", flag.ContinueOnError)
	mode := fs.String("mode", "replay", "evaluation mode (replay|live|record)")
	cassette := fs.String("cassette", "", "path to HTTP record/replay cassette JSON")
	maxRounds := fs.Int("max-rounds", 3, "maximum Lean repair rounds per task")
	maxRequests := fs.Int("max-requests", 16, "hard max LLM HTTP requests")
	maxTokens := fs.Int("max-tokens", 32000, "hard max total LLM tokens")
	maxCostUSD := fs.Float64("max-cost-usd", 0.50, "hard max estimated USD cost")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/eval_proposer", "output directory for eval-proposer-report.json")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	m := strings.ToLower(strings.TrimSpace(*mode))
	if m != "replay" && m != "live" && m != "record" {
		fmt.Fprintf(os.Stderr, "error: unknown --mode %q (expected replay|live|record)\n", *mode)
		return 2
	}
	if *maxRounds <= 0 || *maxRequests <= 0 || *maxTokens <= 0 || *maxCostUSD <= 0 {
		fmt.Fprintln(os.Stderr, "error: --max-rounds, --max-requests, --max-tokens, and --max-cost-usd must all be > 0")
		return 2
	}
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		fmt.Fprintf(os.Stderr, "error creating out dir: %v\n", err)
		return 1
	}
	cpath := strings.TrimSpace(*cassette)
	if m == "replay" && cpath == "" {
		cpath = filepath.Join(*outDir, "replay_cassette.json")
		if err := vade.BuildOfflineReplayCassette(cpath, "", ""); err != nil {
			fmt.Fprintf(os.Stderr, "error building replay cassette: %v\n", err)
			return 1
		}
	}
	if m == "record" && cpath == "" {
		cpath = filepath.Join(*outDir, "recorded_cassette.json")
	}

	budget := vade.DefaultLLMBudget()
	budget.MaxRequests = *maxRequests
	budget.MaxTokens = *maxTokens
	budget.MaxCostUSD = *maxCostUSD

	rep, err := vade.EvaluateProposerBenchmark(context.Background(), vade.ProposerEvalConfig{
		Home:         *home,
		LakeDir:      *lakeDir,
		LeanBin:      *leanBin,
		Mode:         m,
		CassettePath: cpath,
		Endpoint:     strings.TrimSpace(os.Getenv("NOETHER_LLM_ENDPOINT")),
		Model:        strings.TrimSpace(os.Getenv("NOETHER_LLM_MODEL")),
		APIKey:       strings.TrimSpace(os.Getenv("NOETHER_LLM_API_KEY")),
		MaxRounds:    *maxRounds,
		Budget:       budget,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "eval-proposer error: %v\n", err)
		return 1
	}
	reportPath := filepath.Join(*outDir, "eval-proposer-report.json")
	data, _ := json.MarshalIndent(rep, "", "  ")
	if err := os.WriteFile(reportPath, append(data, '\n'), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "write report error: %v\n", err)
		return 1
	}
	if *asJSON {
		fmt.Println(string(data))
		return 0
	}
	fmt.Printf("Noether v42.0 Proposer Eval [%s]: pass@1=%.2f%% pass@k=%.2f%% adv_kill=%.2f%% depth=%d tokens/lemma=%.1f cost/lemma=$%.6f honesty=%v (12/12 OPEN_UNSOLVED)\n",
		rep.ProvenanceLabel, rep.PassAt1Rate*100, rep.PassAtKRate*100, rep.AdversarialKillRate*100,
		rep.CompoundingDepth, rep.TokensPerVerifiedLemma, rep.CostPerVerifiedLemmaUSD, rep.OpenConjectureHonesty)
	return 0
}

func cmdVADEFrontierSynth(args []string) int {
	fs := flag.NewFlagSet("vade frontier-synth", flag.ContinueOnError)
	esMinPrime := fs.Int("es-min-prime", 137, "minimum prime p ≡ 1 (mod 4) to search")
	esCount := fs.Int("es-count", 2, "number of new Erdős–Straus primes to synthesize")
	type2PrimesStr := fs.String("type2-primes", "", "comma-separated Type-II Salez-Mordell primes (e.g. 137)")
	collatzMaxK := fs.Int("collatz-max-k", 5, "maximum Collatz modulus exponent k (2^k)")
	sieveCount := fs.Int("sieve-count", 0, "number of modular prime-sieve composite helper primes to synthesize")
	verifyLean := fs.Bool("verify-lean", true, "cold-verify and promote emitted Lean 4.37.1 modules")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/frontier_synth", "output directory for frontier-synth-report.json")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *esCount <= 0 {
		fmt.Fprintln(os.Stderr, "error: --es-count must be >= 1")
		return 2
	}
	if *collatzMaxK < 2 || *collatzMaxK > 10 {
		fmt.Fprintln(os.Stderr, "error: --collatz-max-k must be between 2 and 10")
		return 2
	}
	var type2Primes []int
	if trimmed := strings.TrimSpace(*type2PrimesStr); trimmed != "" {
		for _, tok := range strings.Split(trimmed, ",") {
			tok = strings.TrimSpace(tok)
			if tok == "" {
				continue
			}
			var p int
			if _, err := fmt.Sscanf(tok, "%d", &p); err != nil || p < 11 {
				fmt.Fprintf(os.Stderr, "error: invalid --type2-primes entry %q\n", tok)
				return 2
			}
			type2Primes = append(type2Primes, p)
		}
	}
	resolvedLean := *leanBin
	if *verifyLean {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.RunFrontierSynthesis(context.Background(), vade.FrontierSynthOptions{
		Home:           *home,
		OutDir:         *outDir,
		LakeDir:        *lakeDir,
		LeanBin:        resolvedLean,
		ESMinPrime:     *esMinPrime,
		ESCount:        *esCount,
		ESTypeIIPrimes: type2Primes,
		CollatzMaxK:    *collatzMaxK,
		SieveCount:     *sieveCount,
		VerifyLean:     *verifyLean,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "frontier-synth error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Noether v45.0 Frontier Synth: es_primes=%v es_type2=%v es_combined=%.6f%% collatz_mod%d=%.4f%% sieve=%v ledger=%s honesty=%v (12/12 OPEN_UNSOLVED)\n",
		rep.LedgerEntry.ESPrimes, rep.LedgerEntry.ESTypeIIPrimes, rep.LedgerEntry.ESTowerCombined.CoveredPct,
		rep.LedgerEntry.CollatzModulus, rep.LedgerEntry.CollatzCoveredPct,
		rep.LedgerEntry.SievePrimes, rep.LedgerPath, rep.LedgerEntry.OpenConjectureHonesty)
	return 0
}

func cmdVADELibAudit(args []string) int {
	fs := flag.NewFlagSet("vade lib-audit", flag.ContinueOnError)
	exportPath := fs.String("export", "", "export a verified portable audit bundle (.tar.gz or dir)")
	bundlePath := fs.String("bundle", "", "path to portable audit bundle (.tar.gz or dir) to verify")
	lockPath := fs.String("lock", "", "path to standalone library.lock.json to verify")
	verifyLean := fs.Bool("verify-lean", true, "cold-rebuild all bundled Lean 4.37.1 modules in an isolated temp home")
	home := fs.String("home", "", "NOETHER_HOME override (used only for --export)")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*exportPath) != "" {
		res, err := vade.ExportAuditBundle(vade.AuditExportOptions{
			Home:    *home,
			OutPath: *exportPath,
			LakeDir: *lakeDir,
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "lib-audit export error: %v\n", err)
			return 1
		}
		if *asJSON {
			b, _ := json.MarshalIndent(res, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("Noether v44.0 Audit Bundle Exported: path=%s format=%s files=%d modules=%d sha256=%s\n",
			res.OutPath, res.Format, res.FileCount, res.Manifest.ModuleCount, res.Manifest.BundleSHA256)
		return 0
	}
	if strings.TrimSpace(*bundlePath) == "" && strings.TrimSpace(*lockPath) == "" {
		fmt.Fprintln(os.Stderr, "error: one of --export, --bundle, or --lock is required")
		return 2
	}
	resolvedLean := *leanBin
	if *verifyLean && strings.TrimSpace(*bundlePath) != "" {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.AuditBundle(context.Background(), vade.AuditVerifyOptions{
		BundlePath: *bundlePath,
		LockPath:   *lockPath,
		LakeDir:    *lakeDir,
		LeanBin:    resolvedLean,
		VerifyLean: *verifyLean,
	})
	if *asJSON && rep != nil {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else if rep != nil {
		fmt.Printf("Noether v44.0 Lib Audit: verified=%v lean_rebuilt=%v modules=%d non_std_axioms=%d lock=%v lib_ledger=%v cov_ledger=%v math_recomp=%v honesty=%v\n",
			rep.Verified, rep.LeanRebuilt, len(rep.ModulesVerified), rep.NonStandardAxioms,
			rep.LockIntact, rep.LibraryLedgerIntact, rep.CoverageLedgerIntact,
			rep.CoverageMathRecomputed, rep.OpenConjectureHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "lib-audit error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADESwarmRun(args []string) int {
	fs := flag.NewFlagSet("vade swarm-run", flag.ContinueOnError)
	workers := fs.Int("workers", 2, "number of concurrent discovery workers (1..16)")
	esMinPrime := fs.Int("es-min-prime", 137, "minimum prime p ≡ 1 (mod 4) to search")
	esCount := fs.Int("es-count", 2, "number of Erdős–Straus primes to synthesize")
	collatzMaxK := fs.Int("collatz-max-k", 4, "maximum Collatz modulus exponent k (2^k)")
	verifyLean := fs.Bool("verify-lean", true, "cold-verify and merge via KernelGatedThreeWayMerge")
	exportBundle := fs.String("export-bundle", "", "optional .tar.gz or dir path to export portable audit bundle after run")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/swarm_run", "output directory for swarm-run-report.json")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *workers < 1 || *workers > 16 {
		fmt.Fprintln(os.Stderr, "error: --workers must be between 1 and 16")
		return 2
	}
	if *esCount <= 0 {
		fmt.Fprintln(os.Stderr, "error: --es-count must be >= 1")
		return 2
	}
	if *collatzMaxK < 2 || *collatzMaxK > 10 {
		fmt.Fprintln(os.Stderr, "error: --collatz-max-k must be between 2 and 10")
		return 2
	}
	resolvedLean := *leanBin
	if *verifyLean {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.RunSwarmDiscovery(context.Background(), vade.SwarmRunOptions{
		Home:             *home,
		OutDir:           *outDir,
		LakeDir:          *lakeDir,
		LeanBin:          resolvedLean,
		Workers:          *workers,
		ESMinPrime:       *esMinPrime,
		ESCount:          *esCount,
		CollatzMaxK:      *collatzMaxK,
		VerifyLean:       *verifyLean,
		ExportBundlePath: *exportBundle,
	})
	if *asJSON && rep != nil {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else if rep != nil {
		fmt.Printf("Noether v44.0 Swarm Run: workers=%d merged=%d/%d failed=%d conflict_retries=%d non_std_axioms=%d bundle=%s honesty=%v (12/12 OPEN_UNSOLVED)\n",
			rep.Workers, rep.MergedItems, rep.TotalItems, rep.FailedItems,
			rep.TotalConflictRetries, rep.NonStandardAxioms, rep.ExportedBundlePath, rep.OpenConjectureHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "swarm-run error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEConsoleSync(args []string) int {
	fs := flag.NewFlagSet("vade console-sync", flag.ContinueOnError)
	baseURL := fs.String("url", "https://noether-console.apps.grok.bot", "Noether Console base URL")
	fixturePath := fs.String("fixture", "", "path to offline ConsoleSnapshotFixture JSON")
	offline := fs.Bool("offline", false, "use built-in verbatim Console snapshot fixture without network")
	maxConcepts := fs.Int("max-concepts", 8, "maximum external concepts to harvest (1..40)")
	verifyLean := fs.Bool("verify-lean", true, "cold-verify normalized pure-core Lean 4.37.1 concepts into library")
	exportBundle := fs.String("export-bundle", "", "optional .tar.gz or dir path to export portable audit bundle")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/console_sync", "output directory for console-sync-report.json")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *maxConcepts < 1 || *maxConcepts > 40 {
		fmt.Fprintln(os.Stderr, "error: --max-concepts must be between 1 and 40")
		return 2
	}
	resolvedLean := *leanBin
	if *verifyLean {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.RunConsoleSync(context.Background(), vade.ConsoleSyncOptions{
		BaseURL:          *baseURL,
		FixturePath:      *fixturePath,
		Offline:          *offline,
		MaxConcepts:      *maxConcepts,
		VerifyLean:       *verifyLean,
		ExportBundlePath: *exportBundle,
		Home:             *home,
		OutDir:           *outDir,
		LakeDir:          *lakeDir,
		LeanBin:          resolvedLean,
	})
	if *asJSON && rep != nil {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else if rep != nil {
		fmt.Printf("Noether v46.0 Console Sync: mode=%s gen=%d stage=%s quarantined=%d promoted=%d rejected=%d non_std_axioms=%d premises=%d honesty=%v (12/12 OPEN_UNSOLVED)\n",
			rep.SourceMode, rep.RemoteGeneration, rep.RemoteStage, rep.QuarantinedCount,
			rep.PromotedCount, rep.RejectedCount, rep.NonStandardAxioms,
			rep.LocalPremiseIndexCount, rep.OpenConjectureHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "console-sync error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEPremise(args []string) int {
	fs := flag.NewFlagSet("vade premise", flag.ContinueOnError)
	query := fs.String("q", "", "premise search query (max 200 chars)")
	dumpPath := fs.String("dump", "", "optional JSONL output path to dump full indexed premise corpus")
	limit := fs.Int("limit", 10, "maximum results to return (1..100)")
	home := fs.String("home", "", "NOETHER_HOME override")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	consoleURL := fs.String("console-url", "", "optional Noether Console URL to federate EXTERNAL_REMOTE_HINT results")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if dp := strings.TrimSpace(*dumpPath); dp != "" {
		idx, err := vade.BuildLocalPremiseIndex(*home, *lakeDir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "premise index error: %v\n", err)
			return 1
		}
		cnt, sha, err := idx.DumpJSONL(dp)
		if err != nil {
			fmt.Fprintf(os.Stderr, "premise dump error: %v\n", err)
			return 1
		}
		out := map[string]any{
			"ok":        true,
			"method":    "bm25_fields",
			"dump_path": dp,
			"count":     cnt,
			"sha256":    sha,
		}
		if *asJSON {
			b, _ := json.MarshalIndent(out, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("Noether v47.0 Premise Dump: path=%s count=%d sha256=%s\n", dp, cnt, sha)
		return 0
	}
	q := strings.TrimSpace(*query)
	if q == "" && fs.NArg() > 0 {
		q = strings.TrimSpace(strings.Join(fs.Args(), " "))
	}
	if q == "" {
		fmt.Fprintln(os.Stderr, "error: --q=<query> or --dump=<path.jsonl> is required")
		return 2
	}
	idx, err := vade.BuildLocalPremiseIndex(*home, *lakeDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "premise index error: %v\n", err)
		return 1
	}
	res := idx.Search(q, *limit)
	if trimmedURL := strings.TrimSpace(*consoleURL); trimmedURL != "" {
		client, cErr := vade.NewConsoleClient(trimmedURL)
		if cErr != nil {
			fmt.Fprintf(os.Stderr, "premise remote client error: %v\n", cErr)
			return 1
		}
		if remote, rErr := client.GetPremise(context.Background(), q); rErr == nil && remote != nil {
			res.Results = append(res.Results, remote.Data.Results...)
			if len(res.Results) > *limit {
				res.Results = res.Results[:*limit]
			}
		}
	}
	if *asJSON {
		b, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Noether v47.0 Premise Search (method=%s indexed=%d query=%q): %d hit(s)\n",
		res.Method, res.IndexedDocs, res.Query, len(res.Results))
	for i, h := range res.Results {
		fmt.Printf("  %2d. [%.4f] (%s/%s) %s — %s:%d\n", i+1, h.Score, h.Source, h.Kind, h.Name, h.File, h.Line)
	}
	return 0
}
func cmdVADELeanGoal(args []string) int {
	fs := flag.NewFlagSet("vade lean-goal", flag.ContinueOnError)
	stmt := fs.String("stmt", "", "Lean 4 proposition statement to probe")
	tactic := fs.String("tactic", "", "single Lean 4 tactic to apply")
	tacticsStr := fs.String("tactics", "", "semicolon-separated Lean 4 tactics to apply")
	importsStr := fs.String("imports", "", "optional comma-separated NoetherSubstrate.* or NoetherLib.* imports")
	home := fs.String("home", "", "NOETHER_HOME override")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*stmt) == "" {
		fmt.Fprintln(os.Stderr, "error: --stmt=<prop> is required")
		return 2
	}
	var tactics []string
	if strings.TrimSpace(*tactic) != "" {
		tactics = append(tactics, strings.TrimSpace(*tactic))
	}
	if strings.TrimSpace(*tacticsStr) != "" {
		for _, tok := range strings.Split(*tacticsStr, ";") {
			if tt := strings.TrimSpace(tok); tt != "" {
				tactics = append(tactics, tt)
			}
		}
	}
	if len(tactics) == 0 {
		fmt.Fprintln(os.Stderr, "error: --tactic or --tactics is required")
		return 2
	}
	var imports []string
	if strings.TrimSpace(*importsStr) != "" {
		for _, tok := range strings.Split(*importsStr, ",") {
			if it := strings.TrimSpace(tok); it != "" {
				imports = append(imports, it)
			}
		}
	}
	resolvedLean := *leanBin
	if p, err := exec.LookPath(*leanBin); err == nil {
		resolvedLean = p
	}
	res, err := vade.EvaluateLeanGoalStep(context.Background(), vade.LeanGoalRequest{
		Statement: *stmt,
		Tactics:   tactics,
		Imports:   imports,
		Home:      *home,
		LakeDir:   *lakeDir,
		LeanBin:   resolvedLean,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "lean-goal error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Noether v47.0 Lean Goal: ok=%v solved=%v remaining=%d\n", res.OK, res.Solved, len(res.RemainingGoals))
	for i, g := range res.RemainingGoals {
		fmt.Printf("Goal %d:\n%s\n", i+1, g)
	}
	if res.CompilerErrors != "" {
		fmt.Fprintf(os.Stderr, "%s\n", res.CompilerErrors)
	}
	return 0
}

func cmdVADEInbox(args []string) int {
	fs := flag.NewFlagSet("vade inbox", flag.ContinueOnError)
	action := fs.String("action", "list", "inbox action: list | sync")
	home := fs.String("home", "", "NOETHER_HOME override")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	switch strings.TrimSpace(*action) {
	case "sync":
		added, total, path, err := vade.SyncQuarantineToInbox(*home)
		if err != nil {
			fmt.Fprintf(os.Stderr, "inbox sync error: %v\n", err)
			return 1
		}
		out := map[string]any{"ok": true, "action": "sync", "added": added, "total": total, "path": path, "label": vade.ExternalUnverifiedLabel}
		if *asJSON {
			b, _ := json.MarshalIndent(out, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("Noether v47.0 Inbox Sync: added=%d total=%d path=%s (label=%s)\n", added, total, path, vade.ExternalUnverifiedLabel)
		return 0
	case "list":
		items, err := vade.ListInbox(*home)
		if err != nil {
			fmt.Fprintf(os.Stderr, "inbox list error: %v\n", err)
			return 1
		}
		out := map[string]any{"ok": true, "action": "list", "total": len(items), "path": vade.InboxPath(*home), "items": items}
		if *asJSON {
			b, _ := json.MarshalIndent(out, "", "  ")
			fmt.Println(string(b))
			return 0
		}
		fmt.Printf("Noether v47.0 Inbox: %d item(s) at %s\n", len(items), vade.InboxPath(*home))
		return 0
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --action %q (want list|sync)\n", *action)
		return 2
	}
}

func cmdVADEOrgansSync(args []string) int {
	fs := flag.NewFlagSet("vade organs-sync", flag.ContinueOnError)
	baseURL := fs.String("url", "https://noether-organs.apps.grok.bot", "Noether Organs base URL")
	offline := fs.Bool("offline", false, "use built-in offline fixture without network")
	verifyLean := fs.Bool("verify-lean", true, "run live Lean 4.37.1 lean-goal probe")
	dumpPremises := fs.String("dump-premises", "", "optional JSONL output path for premise corpus dump")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/organs_sync", "output directory for organs-sync-report.json")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	resolvedLean := *leanBin
	if *verifyLean {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.RunOrgansSync(context.Background(), vade.OrgansSyncOptions{
		BaseURL:          *baseURL,
		Offline:          *offline,
		VerifyLean:       *verifyLean,
		DumpPremisesPath: *dumpPremises,
		Home:             *home,
		OutDir:           *outDir,
		LakeDir:          *lakeDir,
		LeanBin:          resolvedLean,
	})
	if *asJSON && rep != nil {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else if rep != nil {
		fmt.Printf("Noether v47.0 Organs Sync: mode=%s parity=%d/%d inbox=%d premises=%d goal_probe_ok=%v honesty=%v (12/12 OPEN_UNSOLVED)\n",
			rep.SourceMode, rep.ParityClosedCount, len(rep.ParityMatrix), rep.InboxTotal,
			rep.PremiseDumpCount, rep.GoalProbeOK, rep.OpenConjectureHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "organs-sync error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEMathBenchSync(args []string) int {
	fs := flag.NewFlagSet("vade mathbench-sync", flag.ContinueOnError)
	baseURL := fs.String("url", "https://mathbench.apps.grok.bot", "MathBench base URL")
	tag := fs.String("tag", "unit fractions", "Erdos catalog tag filter")
	openOnly := fs.Bool("open", true, "filter to open catalog entries")
	limit := fs.Int("limit", 25, "max Erdős targets to mirror into inbox")
	offline := fs.Bool("offline", false, "use built-in offline fixture without network")
	verifyLean := fs.Bool("verify-lean", true, "run local stateful Lean 4.37.1 session + backtrack + #print axioms check")
	agent := fs.String("agent", "noether", "agent label recorded on local leaderboard")
	home := fs.String("home", "", "NOETHER_HOME override")
	outDir := fs.String("out", "discoveries/mathbench_sync", "output directory for mathbench-sync-report.json")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	resolvedLean := *leanBin
	if *verifyLean {
		if p, err := exec.LookPath(*leanBin); err == nil {
			resolvedLean = p
		}
	}
	rep, err := vade.RunMathBenchSync(context.Background(), vade.MathBenchSyncOptions{
		BaseURL:    *baseURL,
		Tag:        *tag,
		OpenOnly:   *openOnly,
		Limit:      *limit,
		Offline:    *offline,
		VerifyLean: *verifyLean,
		AgentLabel: *agent,
		Home:       *home,
		OutDir:     *outDir,
		LakeDir:    *lakeDir,
		LeanBin:    resolvedLean,
	})
	if *asJSON && rep != nil {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else if rep != nil {
		fmt.Printf("Noether v48.0 MathBench Sync: mode=%s catalog=%d tags=%d synced=%d inbox=%d local_verified=%v leaderboard=%d honesty=%v (12/12 OPEN_UNSOLVED)\n",
			rep.SourceMode, rep.CatalogTotal, rep.CatalogTagsCount, rep.SyncedTargetsCount,
			rep.InboxTotal, rep.LocalSessionVerified, rep.LeaderboardTotal, rep.OpenConjectureHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "mathbench-sync error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEMathBenchSession(args []string) int {
	fs := flag.NewFlagSet("vade mathbench-session", flag.ContinueOnError)
	action := fs.String("action", "leaderboard", "session action: start | tactic | backtrack | finish | automate | leaderboard")
	sessionID := fs.String("session", "", "existing session ID")
	stmt := fs.String("stmt", "", "single-line Lean 4 proposition")
	tactic := fs.String("tactic", "", "single-line Lean 4 tactic")
	importsStr := fs.String("imports", "", "optional comma-separated NoetherSubstrate.* or NoetherLib.* imports")
	agent := fs.String("agent", "noether", "agent label recorded on local leaderboard")
	home := fs.String("home", "", "NOETHER_HOME override")
	lakeDir := fs.String("lake-dir", "substrate", "path to pinned substrate")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	var imports []string
	if strings.TrimSpace(*importsStr) != "" {
		for _, tok := range strings.Split(*importsStr, ",") {
			if it := strings.TrimSpace(tok); it != "" {
				imports = append(imports, it)
			}
		}
	}
	resolvedLean := *leanBin
	if p, err := exec.LookPath(*leanBin); err == nil {
		resolvedLean = p
	}
	emit := func(v any) int {
		_ = *asJSON
		b, _ := json.MarshalIndent(v, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	switch strings.TrimSpace(*action) {
	case "start":
		s, err := vade.StartMathBenchSession(context.Background(), vade.MathBenchSessionStartRequest{
			AgentLabel: *agent,
			Statement:  *stmt,
			Imports:    imports,
			Home:       *home,
			LakeDir:    *lakeDir,
			LeanBin:    resolvedLean,
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session start error: %v\n", err)
			return 1
		}
		return emit(s)
	case "tactic":
		s, res, err := vade.ApplyMathBenchTactic(context.Background(), vade.MathBenchTacticRequest{
			SessionID: *sessionID,
			Tactic:    *tactic,
			Home:      *home,
			LakeDir:   *lakeDir,
			LeanBin:   resolvedLean,
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session tactic error: %v\n", err)
			return 1
		}
		return emit(map[string]any{"session": s, "step": res})
	case "backtrack":
		s, err := vade.BacktrackMathBenchSession(context.Background(), *home, *sessionID, *lakeDir, resolvedLean)
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session backtrack error: %v\n", err)
			return 1
		}
		return emit(s)
	case "finish":
		s, rec, err := vade.FinishMathBenchSession(context.Background(), *home, *sessionID, *lakeDir, resolvedLean)
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session finish error: %v\n", err)
			return 1
		}
		return emit(map[string]any{"session": s, "result": rec})
	case "automate":
		rec, err := vade.AutomateMathBenchGoal(context.Background(), vade.MathBenchAutomateRequest{
			AgentLabel: *agent,
			Statement:  *stmt,
			Imports:    imports,
			Home:       *home,
			LakeDir:    *lakeDir,
			LeanBin:    resolvedLean,
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session automate error: %v\n", err)
			return 1
		}
		return emit(rec)
	case "leaderboard":
		lb, err := vade.ReadMathBenchLeaderboard(*home)
		if err != nil {
			fmt.Fprintf(os.Stderr, "mathbench-session leaderboard error: %v\n", err)
			return 1
		}
		return emit(lb)
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --action %q (want start|tactic|backtrack|finish|automate|leaderboard)\n", *action)
		return 2
	}
}
