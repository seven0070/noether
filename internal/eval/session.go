package eval

import (
	"noether/internal/ast"
	"noether/internal/kernel"
	"noether/internal/value"
)

// Session preserves lexical environment, registered dims/units, and emitted proof obligations
// across interactive REPL inputs.
type Session struct {
	Eval *Evaluator
}

// NewSession creates a new persistent REPL evaluation session.
func NewSession(opts Options) *Session {
	return &Session{Eval: NewEvaluator(opts)}
}

// ExecFile executes a parsed AST file inside the session's persistent global scope.
func (s *Session) ExecFile(f *ast.File) (value.Value, error) {
	return s.Eval.ExecFile(f, s.Eval.Global, false)
}

// Env returns the session's global environment.
func (s *Session) Env() *value.Env {
	return s.Eval.Global
}

// Obligations returns all obligations emitted during the session.
func (s *Session) Obligations() []kernel.Obligation {
	return s.Eval.Obligations
}

// BuildCert finalizes a cert/v1 (or cert/v2 if any obligation uses a v2 rule) certificate from all session obligations.
func (s *Session) BuildCert(sourceSHA string) *kernel.Cert {
	return FinalizeAutoCert(sourceSHA, s.Eval.Obligations)
}
