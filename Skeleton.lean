module

public import ExactObstruction

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
namespace NaturalCoherence.TensorTest
open QuasiCore Localized
noncomputable section
universe u
variable {X Y : SSet.{u}}
theorem components (i : X ⟶ Y) (h : Function.Bijective (i.app (op ⦋0⦌)))
    (k : Function.Surjective (i.app (op ⦋1⦌))) : Function.Bijective (mapπ₀ i) := by
  let e := Equiv.ofBijective _ h
  have edge (a b : Y _⦋0⦌) (p : Y.Edge a b) : π₀.mk (e.symm a) = π₀.mk (e.symm b) := by
    obtain ⟨s,hs⟩ := k p.edge
    apply π₀.sound
    refine ⟨s, e.eq_symm_apply.mpr ?_, e.eq_symm_apply.mpr ?_⟩
    · exact ((i.naturality_apply (SimplexCategory.δ 1).op s).trans
        (congrArg (Y.δ 1) hs)).trans p.src_eq
    · exact ((i.naturality_apply (SimplexCategory.δ 0).op s).trans
        (congrArg (Y.δ 0) hs)).trans p.tgt_eq
  let r := π₀.lift (X := Y) (fun x => π₀.mk (e.symm x)) edge
  refine ⟨Function.LeftInverse.injective (g := r) ?_,Function.RightInverse.surjective (g := r) ?_⟩
  · intro c
    induction c using π₀.rec with | mk a => exact congrArg (π₀.mk (X := X)) (e.symm_apply_apply a)
  · intro c
    induction c using π₀.rec with | mk a => exact congrArg (π₀.mk (X := Y)) (e.apply_symm_apply a)

abbrev test (n : ℕ) (X : SSet.{u}) := (∂Δ[n+2]).ι ▷ X
lemma low (n : ℕ) (X : SSet.{u}) (m : ℕ) (h : m < n+2) :
    Function.Bijective ((test n X).app (op ⦋m⦌)) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change (a.val,b) = (c.val,d) at e
    have es := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) es
  · rintro ⟨a,b⟩
    refine ⟨(⟨a,?_⟩,b),rfl⟩
    intro f
    have := Fintype.card_le_of_surjective _ f
    change Fintype.card (Fin (n+2+1)) ≤ Fintype.card (Fin (m+1)) at this
    simp only [Fintype.card_fin] at this
    omega

theorem bij (n : ℕ) (X : SSet.{u}) : Function.Bijective (mapπ₀ (test n X)) :=
  components _ (low n X 0 (by omega)) (low n X 1 (by omega)).2
end
end NaturalCoherence.TensorTest

