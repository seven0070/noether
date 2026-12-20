package kernel

// ValidStatus reports whether s is a known epistemic ProofStatus literal.
func ValidStatus(s Status) bool {
	switch s {
	case StatusProved, StatusRefuted, StatusCertified, StatusBounded, StatusChecked, StatusUnknown:
		return true
	default:
		return false
	}
}

// ValidRule reports whether r is a known kernel proof rule.
func ValidRule(r Rule) bool {
	switch r {
	case RuleRefl,
		RuleSym,
		RuleTrans,
		RuleCong,
		RulePolyEq,
		RuleLinArith,
		RuleIntervalBound,
		RuleSatUnsatRup,
		RuleSatModel,
		RuleBoundedForall,
		RuleInduction1D,
		RulePrimeCert,
		RuleSOS,
		RuleBuckinghamPi,
		RuleCheckedSim,
		RuleRuntimeCheck,
		RuleCollatzSieve,
		RuleCollatzRange:
		return true
	default:
		return IsV2Rule(r)
	}
}

// IsV2Rule reports whether r is one of the 11 cert/v2 proof rules.
// cert/v2 rules are strictly forbidden inside cert/v1 certificates.
func IsV2Rule(r Rule) bool {
	switch r {
	case RuleGrobnerIdeal,
		RuleNullstellensatz,
		RuleSmtUnsat,
		RuleSmtModel,
		RuleMatCert,
		RuleOdeEnclosure,
		RuleQuantumCert,
		RulePdeMonitor,
		RuleBmcCert,
		RuleSynthCert,
		RuleLoopInvariant:
		return true
	default:
		return false
	}
}

// String implements fmt.Stringer.
func (s Status) String() string {
	return string(s)
}

// IsStrong reports whether s represents a strong kernel-established verdict
// (PROVED, REFUTED, or CERTIFIED), as opposed to BOUNDED, CHECKED, or UNKNOWN.
func (s Status) IsStrong() bool {
	switch s {
	case StatusProved, StatusRefuted, StatusCertified:
		return true
	default:
		return false
	}
}

// statusRank orders honesty levels from weakest (0) to strongest (5).
// UNKNOWN < REFUTED < CHECKED < BOUNDED < CERTIFIED < PROVED so that:
//   - UNKNOWN always dominates any combination
//   - REFUTED is never hidden behind CHECKED/BOUNDED/CERTIFIED/PROVED
//   - BOUNDED is never promoted to CERTIFIED/PROVED
//   - CHECKED is never promoted to BOUNDED/CERTIFIED/PROVED
func statusRank(s Status) int {
	switch s {
	case StatusUnknown:
		return 0
	case StatusRefuted:
		return 1
	case StatusChecked:
		return 2
	case StatusBounded:
		return 3
	case StatusCertified:
		return 4
	case StatusProved:
		return 5
	default:
		return -1
	}
}

// Combine returns the weakest honesty level between s and other.
// Unknown or invalid statuses always yield StatusUnknown.
func (s Status) Combine(other Status) Status {
	rs := statusRank(s)
	ro := statusRank(other)
	if rs < 0 || ro < 0 {
		return StatusUnknown
	}
	if rs <= ro {
		return s
	}
	return other
}

// computeOverallStatus combines the statuses of all obligations into a single
// honest overall status. An empty obligation slice yields StatusUnknown.
func computeOverallStatus(obs []Obligation) Status {
	if len(obs) == 0 {
		return StatusUnknown
	}
	overall := obs[0].Status
	if !ValidStatus(overall) {
		return StatusUnknown
	}
	for i := 1; i < len(obs); i++ {
		overall = overall.Combine(obs[i].Status)
	}
	return overall
}
