module

public import Cells

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed
namespace NaturalCoherence.TensorTest
open QuasiCore Localized
noncomputable section
universe u
theorem flat_full {A B : SSet.{u}} (φ : A ⟶ B) [Mono φ]
    (hfull : ∀ (m : ℕ) (s : B _⦋m + 1⦌),
      (∀ k : Fin (m + 2), ∃ a, φ.app _ a = B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op s) →
        ∃ a, φ.app _ a = s)
    (hB : Flat B) : Flat A := by
    intro n b
    let m := n+1
    obtain ⟨σ, hσ⟩ := hB n (b ≫ φ)
    obtain ⟨a, ha⟩ := hfull m (yonedaEquiv σ) (fun k => ⟨b.app _ (bdVertex m k), by
      have h1 := congrArg (fun f => f.app (op ⦋0⦌) (bdVertex m k)) hσ
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
      rw [← h1]
      change σ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k)) = _
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]⟩)
    refine ⟨yonedaEquiv.symm a, ?_⟩
    rw [← cancel_mono φ, Category.assoc, yonedaEquiv_symm_comp, ha, Equiv.symm_apply_apply, hσ]


variable {Q : SSet.{u+1}} [Q.Quasicategory] (L : SSet.{u} ⥤ Ho Q) [L.IsLocalization weak]
theorem loopsFlat (E : Cells L) :
    Flat (LMap (CorePi.V Q) (CorePi.point L) (CorePi.point L)) := by
  let x := CorePi.point L
  exact @flat_full _ _ _ (lmapMap_mono (core Q).ι x x) (core_lmap_full x x) (flat L E (disc (ULift.{u} Bool)) (ULift.{u} Bool))
end
end NaturalCoherence.TensorTest

