module

public import FlatLoops

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.TensorTest
open QuasiCore
noncomputable section
universe u
variable {TargetSpace : SSet.{u}}
lemma atV {n : ℕ} (t : Δ[n] ⟶ disc (π₀ TargetSpace)) (a : Δ[0] ⟶ Δ[n]) :
    SSet.yonedaEquiv (a ≫ t) = (show (disc (π₀ TargetSpace)) _⦋0⦌ from (show π₀ TargetSpace from SSet.yonedaEquiv t)) := by
  obtain ⟨t,rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  rw [Equiv.apply_symm_apply]
  rfl

theorem trivial (h : Flat TargetSpace) (k : ∀ p q : TargetSpace _⦋0⦌, π₀.mk p = π₀.mk q → Nonempty (TargetSpace.Edge p q)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toDiscπ₀ TargetSpace) := by
  rw [rlp_monomorphisms]
  rintro A B i ⟨m⟩
  refine ⟨fun {b t} sq => ?_⟩
  cases m with
  | zero =>
    obtain ⟨x,hx⟩ := π₀.mk_surjective (show π₀ TargetSpace from SSet.yonedaEquiv t)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm x, SSet.boundary.hom_ext₀,?_⟩⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_symm_comp,Equiv.apply_symm_apply,toDiscπ₀_app_zero]
    exact hx
  | succ n =>
    have z (a : Δ[0] ⟶ (∂Δ[n+1] : SSet.{u})) :
        π₀.mk (SSet.yonedaEquiv (a ≫ b)) = (show π₀ TargetSpace from SSet.yonedaEquiv t) := by
      rw [← toDiscπ₀_app_zero]
      change SSet.yonedaEquiv ((a ≫ b) ≫ toDiscπ₀ TargetSpace) = _
      rw [Category.assoc,sq.w,← Category.assoc]
      exact atV t _
    have fill : ∃ g : Δ[n+1] ⟶ TargetSpace, (∂Δ[n+1]).ι ≫ g = b := by
      cases n with
      | succ n => exact h n b
      | zero =>
        obtain ⟨e⟩ := k (boundaryOneSrc b) (boundaryOneTgt b) ((z _).trans (z _).symm)
        refine ⟨SSet.yonedaEquiv.symm e.edge, SSet.boundary.hom_ext fun j => ?_⟩
        rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
        fin_cases j
        · rw [Fin.zero_eta, Edge.tgt_eq, boundaryOneTgt, Equiv.symm_apply_apply]
        · rw [Fin.mk_one, Edge.src_eq, boundaryOneSrc, Equiv.symm_apply_apply]
    obtain ⟨g,hg⟩ := fill
    refine ⟨⟨⟨g,hg,?_⟩⟩⟩
    apply SSet.yonedaEquiv.injective
    let a := SSet.yonedaEquiv.symm (bdVertex.{u} n 0)
    have w : (a ≫ (∂Δ[n+1]).ι) ≫ g ≫ toDiscπ₀ TargetSpace = (a ≫ (∂Δ[n+1]).ι) ≫ t := by
      rw [Category.assoc,← Category.assoc (∂Δ[n+1]).ι,hg,sq.w,Category.assoc]
    exact (atV _ _).symm.trans ((congrArg SSet.yonedaEquiv w).trans (atV _ _))
end
end NaturalCoherence.TensorTest

