module

public import Descent
public import InputTransfer

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

/-- All base points of the original realization, with dimension n+2. -/
theorem obstruction (A : SSet.{0}) (n : ℕ) :
    (∀ b : UniformBoundary A (n+2), ∃ ω, IsNaturalFiller b ω) ↔
      ∀ x : SSet.toTop.obj A, Subsingleton (π_ (n+1) (SSet.toTop.obj A) x) := by
  rw [RealObstruction.input_classes]
  constructor
  · exact fun h x => (equiv x n).subsingleton_congr.mp (h (pt x))
  · intro h y
    obtain ⟨x,rfl⟩ := (TopCat.toSSetObj₀Equiv (X := SSet.toTop.obj A)).symm.surjective y
    exact (equiv x n).subsingleton_congr.mpr (h x)
end
end NaturalCoherence.Stick
