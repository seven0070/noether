package eval

import (
	"noether/internal/kernel"
)

// hasV2Rule reports whether obs or any nested sub-proof uses a cert/v2 rule.
func hasV2Rule(obs []kernel.Obligation) bool {
	for i := range obs {
		if kernel.IsV2Rule(obs[i].Rule) {
			return true
		}
		if len(obs[i].SubProofs) > 0 && hasV2Rule(obs[i].SubProofs) {
			return true
		}
	}
	return false
}

// FinalizeAutoCert returns a cert/v2 certificate if any obligation (top-level or
// nested inside SubProofs) uses a v2 rule; otherwise it returns a cert/v1
// certificate for 100% backward compatibility with v1 demos and fixtures.
func FinalizeAutoCert(sourceSHA256 string, obs []kernel.Obligation) *kernel.Cert {
	if hasV2Rule(obs) {
		return kernel.FinalizeCertV2(sourceSHA256, obs)
	}
	return kernel.FinalizeCert(sourceSHA256, obs)
}
