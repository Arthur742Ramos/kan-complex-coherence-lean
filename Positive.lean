module

public import Groups
public import Canonical

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

/-- This group equivalence is induced by the adjoint of the actual inclusion. -/
theorem canonical (z : π_ (n+1) (Real x) (vertex x)) :
    realization x n z = induced (evaluation x) (eval_vertex x) n z := by
  obtain ⟨α,rfl⟩ := (source x n).surjective z
  exact (realizes α).trans (evaluation_class α).symm
#print axioms realization
#print axioms canonical
#print axioms natural
#print axioms obstruction
#print axioms mul
end
end NaturalCoherence.Stick
