package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"strings"
	"syscall"
	"time"

	"noether/internal/vade"
)

func cmdVADEIdentityKeygen(args []string) int {
	fs := flag.NewFlagSet("vade identity-keygen", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "NOETHER_HOME override")
	label := fs.String("label", "", "optional identity label")
	outPath := fs.String("out", "", "output path (defaults to $NOETHER_HOME/identity/ed25519.json)")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	key, err := vade.GenerateIdentityKey(*label)
	if err != nil {
		fmt.Fprintf(os.Stderr, "identity-keygen error: %v\n", err)
		return 1
	}
	path := strings.TrimSpace(*outPath)
	if path == "" {
		path = vade.IdentityKeyPath(*home)
	}
	if err := vade.SaveIdentityKey(path, key); err != nil {
		fmt.Fprintf(os.Stderr, "identity-keygen error: %v\n", err)
		return 1
	}
	pub := key.PublicOnly()
	if *asJSON {
		b, _ := json.MarshalIndent(map[string]any{
			"path":       path,
			"key_id":     pub.KeyID,
			"public_key": pub.PublicKey,
			"label":      pub.Label,
			"created_at": pub.CreatedAt,
		}, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Wrote Ed25519 identity key_id=%s path=%s\n", pub.KeyID, path)
	return 0
}

func cmdVADEIdentitySign(args []string) int {
	fs := flag.NewFlagSet("vade identity-sign", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	kind := fs.String("kind", "", "attestation kind: human_gate_promotion|audit_bundle|worker_result")
	payload := fs.String("payload", "", "canonical payload to sign")
	subject := fs.String("subject", "", "subject hash (defaults to payload)")
	approver := fs.String("approver", "", "human-gate approver")
	verifier := fs.String("verifier", "", "verifier identity")
	worker := fs.String("worker", "", "worker id for worker_result")
	home := fs.String("home", "", "NOETHER_HOME override")
	keyPath := fs.String("key", "", "path to Ed25519 identity JSON")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*kind) == "" || strings.TrimSpace(*payload) == "" {
		fmt.Fprintln(os.Stderr, "error: --kind and --payload are required")
		return 2
	}
	path := strings.TrimSpace(*keyPath)
	if path == "" {
		path = vade.IdentityKeyPath(*home)
	}
	key, err := vade.LoadIdentityKey(path)
	if err != nil {
		fmt.Fprintf(os.Stderr, "identity-sign error: %v\n", err)
		return 1
	}
	subjectHash := strings.TrimSpace(*subject)
	if subjectHash == "" {
		subjectHash = strings.TrimSpace(*payload)
	}
	var att *vade.SignedAttestation
	switch strings.TrimSpace(*kind) {
	case vade.AttestKindHumanGate:
		att, err = vade.SignHumanGatePromotion(key, *approver, *verifier, subjectHash, *payload)
	case vade.AttestKindAuditBundle:
		att, err = vade.SignAuditBundleAttestation(key, *verifier, subjectHash, *payload)
	case vade.AttestKindWorkerResult:
		att, err = vade.SignWorkerResultAttestation(key, *worker, subjectHash, subjectHash, *payload)
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --kind %q\n", *kind)
		return 2
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "identity-sign error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(att, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Signed %s key_id=%s signature=%s\n", att.Kind, att.KeyID, att.Signature)
	return 0
}

func cmdVADEIdentityVerify(args []string) int {
	fs := flag.NewFlagSet("vade identity-verify", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	attPath := fs.String("attestation", "", "path to signed attestation JSON")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*attPath) == "" {
		fmt.Fprintln(os.Stderr, "error: --attestation is required")
		return 2
	}
	raw, err := os.ReadFile(*attPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "identity-verify error: %v\n", err)
		return 1
	}
	var att vade.SignedAttestation
	if err := json.Unmarshal(raw, &att); err != nil {
		fmt.Fprintf(os.Stderr, "identity-verify error: %v\n", err)
		return 1
	}
	if err := vade.VerifyAttestation(att); err != nil {
		fmt.Fprintf(os.Stderr, "identity-verify error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(map[string]any{"verified": true, "kind": att.Kind, "key_id": att.KeyID}, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("Attestation verified kind=%s key_id=%s\n", att.Kind, att.KeyID)
	return 0
}

func cmdVADELedgerVerify(args []string) int {
	fs := flag.NewFlagSet("vade ledger-verify", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	home := fs.String("home", "", "NOETHER_HOME override")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	libRep, libErr := vade.VerifyLibraryLedgerCustody(*home)
	covRep, covErr := vade.VerifyCoverageLedgerCustody(*home)
	ok := libErr == nil && covErr == nil
	if *asJSON {
		b, _ := json.MarshalIndent(map[string]any{
			"library":  libRep,
			"coverage": covRep,
			"ok":       ok,
		}, "", "  ")
		fmt.Println(string(b))
	} else if libRep != nil {
		fmt.Printf("Library ledger: entries=%d intact=%v signed=%d unsigned=%d\n",
			libRep.Entries, libRep.HashChainIntact, libRep.SignedEntries, libRep.UnsignedEntries)
		if covRep != nil {
			fmt.Printf("Coverage ledger: entries=%d intact=%v signed=%d unsigned=%d\n",
				covRep.Entries, covRep.HashChainIntact, covRep.SignedEntries, covRep.UnsignedEntries)
		}
	}
	if !ok {
		if libErr != nil {
			fmt.Fprintf(os.Stderr, "ledger-verify library error: %v\n", libErr)
		}
		if covErr != nil {
			fmt.Fprintf(os.Stderr, "ledger-verify coverage error: %v\n", covErr)
		}
		return 1
	}
	return 0
}

func cmdVADESwarmCoord(args []string) int {
	fs := flag.NewFlagSet("vade swarm-coord", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	addr := fs.String("addr", "127.0.0.1:8770", "coordinator listen address")
	home := fs.String("home", "", "NOETHER_HOME override")
	queuePath := fs.String("queue", "", "dist queue JSONL path")
	leaseMs := fs.Int("lease-ms", 15000, "lease TTL in milliseconds")
	jobsPath := fs.String("jobs", "", "optional JSON array of swarm-net work items")
	verifyLean := fs.Bool("verify-lean", false, "merge completed modules via KernelGatedThreeWayMerge")
	lakeDir := fs.String("lake-dir", "substrate", "pinned substrate directory")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON listen metadata")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	qpath := strings.TrimSpace(*queuePath)
	if qpath == "" {
		qpath = vade.ResolveNoetherHome(*home) + "/swarm-net/dist_queue.jsonl"
	}
	var works []vade.SwarmNetWork
	if strings.TrimSpace(*jobsPath) != "" {
		raw, err := os.ReadFile(*jobsPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "swarm-coord error: %v\n", err)
			return 1
		}
		if err := json.Unmarshal(raw, &works); err != nil {
			fmt.Fprintf(os.Stderr, "swarm-coord error: %v\n", err)
			return 1
		}
	}
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer cancel()
	coord, err := vade.StartSwarmNetCoordinator(ctx, vade.SwarmNetCoordinatorConfig{
		Home:       *home,
		QueuePath:  qpath,
		Addr:       *addr,
		LeaseTTL:   time.Duration(*leaseMs) * time.Millisecond,
		LakeDir:    *lakeDir,
		LeanBin:    *leanBin,
		VerifyLean: *verifyLean,
		Works:      works,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "swarm-coord error: %v\n", err)
		return 1
	}
	defer coord.Close()
	if *asJSON {
		b, _ := json.MarshalIndent(map[string]any{"url": coord.URL(), "addr": coord.Addr()}, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("Swarm coordinator listening on %s\n", coord.URL())
	}
	<-ctx.Done()
	return 0
}

func cmdVADESwarmWorker(args []string) int {
	fs := flag.NewFlagSet("vade swarm-worker", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	coordURL := fs.String("coord", "", "coordinator base URL")
	workerID := fs.String("id", "", "worker id")
	home := fs.String("home", "", "NOETHER_HOME override")
	keyPath := fs.String("key", "", "path to Ed25519 identity JSON")
	verifyLean := fs.Bool("verify-lean", false, "run Lean verification on leased jobs")
	lakeDir := fs.String("lake-dir", "substrate", "pinned substrate directory")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	dieAfter := fs.Bool("die-after-lease", false, "simulate worker death after first lease")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if strings.TrimSpace(*coordURL) == "" || strings.TrimSpace(*workerID) == "" {
		fmt.Fprintln(os.Stderr, "error: --coord and --id are required")
		return 2
	}
	path := strings.TrimSpace(*keyPath)
	if path == "" {
		path = vade.IdentityKeyPath(*home)
	}
	key, err := vade.LoadIdentityIfPresent(*home)
	if strings.TrimSpace(*keyPath) != "" {
		key, err = vade.LoadIdentityKey(path)
	} else if key == nil && err == nil {
		key, err = vade.EnsureIdentityKey(*home, *workerID)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "swarm-worker error: %v\n", err)
		return 1
	}
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer cancel()
	if err := vade.RunSwarmNetWorker(ctx, vade.SwarmNetWorkerConfig{
		CoordURL:      *coordURL,
		WorkerID:      *workerID,
		Identity:      key,
		Executor:      vade.DefaultSwarmNetExecutor(*leanBin, *lakeDir, *verifyLean),
		DieAfterLease: *dieAfter,
	}); err != nil {
		fmt.Fprintf(os.Stderr, "swarm-worker error: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADESwarmNet(args []string) int {
	fs := flag.NewFlagSet("vade swarm-net", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	workers := fs.Int("workers", 3, "number of loopback workers")
	leaseMs := fs.Int("lease-ms", 400, "lease TTL in milliseconds")
	dieWorker := fs.String("die-worker", "worker-00", "worker id that dies after first lease (empty to disable)")
	home := fs.String("home", "", "NOETHER_HOME override")
	verifyLean := fs.Bool("verify-lean", false, "cold-verify and merge via KernelGatedThreeWayMerge")
	lakeDir := fs.String("lake-dir", "substrate", "pinned substrate directory")
	leanBin := fs.String("lean-bin", "lean", "path to lean binary")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *workers < 1 || *workers > 16 {
		fmt.Fprintln(os.Stderr, "error: --workers must be between 1 and 16")
		return 2
	}
	resolvedHome := vade.ResolveNoetherHome(*home)
	queuePath := resolvedHome + "/swarm-net/dist_queue.jsonl"
	works := []vade.SwarmNetWork{
		{GoalName: "swarm_net_true_a", Statement: "True", Domain: "logic", ModuleName: "SwarmNetA", Source: "theorem swarm_net_true_a : True := trivial\n"},
		{GoalName: "swarm_net_true_b", Statement: "True", Domain: "logic", ModuleName: "SwarmNetB", Source: "theorem swarm_net_true_b : True := trivial\n"},
		{GoalName: "swarm_net_true_c", Statement: "True", Domain: "logic", ModuleName: "SwarmNetC", Source: "theorem swarm_net_true_c : True := trivial\n"},
		{GoalName: "swarm_net_true_d", Statement: "True", Domain: "logic", ModuleName: "SwarmNetD", Source: "theorem swarm_net_true_d : True := trivial\n"},
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	st, err := vade.RunSwarmNetBatch(ctx, vade.SwarmNetCoordinatorConfig{
		Home:       resolvedHome,
		QueuePath:  queuePath,
		Addr:       "127.0.0.1:0",
		LeaseTTL:   time.Duration(*leaseMs) * time.Millisecond,
		LakeDir:    *lakeDir,
		LeanBin:    *leanBin,
		VerifyLean: *verifyLean,
		Works:      works,
	}, *workers, nil, strings.TrimSpace(*dieWorker))
	if *asJSON && st != nil {
		b, _ := json.MarshalIndent(st, "", "  ")
		fmt.Println(string(b))
	} else if st != nil {
		fmt.Printf("Swarm-net: verified=%d failed=%d requeued=%d merged=%v honesty=%v\n",
			st.Stats.Verified, st.Stats.Failed, st.RequeuedExpired, st.Merged, st.OpenHonesty)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "swarm-net error: %v\n", err)
		return 1
	}
	return 0
}
