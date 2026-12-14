module

public import Multiplication
public import Obstruction

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

open SplitClasses
lemma paired (α β : C x n) :
    ∃ γ : C x n, source x n γ = source x n α * source x n β ∧
      target x n γ = target x n α * target x n β := by
  induction α using Quot.ind with | _ p =>
  induction β using Quot.ind with | _ q =>
  obtain ⟨r,⟨m⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last n)
  obtain ⟨l⟩ := sendMul (sSetTopAdj.unit.app (K x)) (vEq x) m
  obtain ⟨k⟩ := sendMul (basedSubcomplex (pt x)).ι (a := a x) (b := pt x) rfl m
  exact ⟨HomotopyClasses.mk r,mul l,mul k⟩

/-- Positive-degree comparison using actual cubical groups at the specified point. -/
def realization (x : T) (n : ℕ) :
    π_ (n+1) (Real x) (vertex x) ≃* π_ (n+1) T x where
  toEquiv := (source x n).symm.trans (target x n)
  map_mul' u v := by
    obtain ⟨p,rfl⟩ := (source x n).surjective u
    obtain ⟨q,rfl⟩ := (source x n).surjective v
    obtain ⟨r,h,k⟩ := paired p q
    change target x n ((source x n).symm (_ * _)) = target x n ((source x n).symm _) * target x n ((source x n).symm _)
    rw [← h,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,k]

theorem realizes (α : C x n) :
    realization x n (source x n α) = target x n α :=
  congrArg (target x n) ((source x n).symm_apply_apply α)
end
end NaturalCoherence.Stick
