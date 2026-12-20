package revad

import "noether/internal/dim"

// Var references a node index inside a Tape along with its exact physical dimension.
type Var struct {
	ID  int
	Dim dim.Vec
}
