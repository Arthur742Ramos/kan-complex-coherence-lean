module

public import SelHom

@[expose] public section

open CategoryTheory SSet Simplicial Limits
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps PresheafKleisli
noncomputable section
universe u

lemma rangeS {B : SSet.{u+1}} (g : B ⟶ Z.{u}) :
    (∃ k : B ⟶ Selected, k ≫ incS = g) ↔
    ∀ b : B _⦋0⦌, keep (π₀.mk (g.app _ b)) := by
  classical
  constructor
  · rintro ⟨k,rfl⟩ b
    let x := (k ≫ incS).app _ b
    have e : (retain pair).app _ x = x := congrArg (fun l : Selected ⟶ Z => l.app _ (k.app _ b)) inc_fixed
    let a := (unit W).app _ pair.{u}
    change (if keep ((toDiscπ₀ Z).app _ x) then x else (const a : Z ⟶ Z).app _ x) = x at e
    rw [toDiscπ₀_app_zero,atZero] at e
    change keep (π₀.mk x)
    split at e
    · assumption
    · rw [← e]
      exact Eq.mpr (congrFun keep_spec (π₀.mk pair)) pairGood
  · intro h
    refine ⟨g ≫ retS,?_⟩
    rw [Category.assoc,splitS]
    ext m x
    have p : keep ((toDiscπ₀ Z).app m (g.app m x)) := by
      change keep (π₀.mk (Z.map (SimplexCategory.const ⦋0⦌ m.unop 0).op (g.app m x)))
      rw [← g.naturality_apply]
      exact h _
    exact if_pos p

lemma basepoint : (exhibitS ≫ incS).app (Opposite.op ⦋0⦌) twoV.{u} =
    (unit W).app _ pair.{u} := by
  unfold exhibitS
  rw [Category.assoc,splitS,section_fixed]
  rfl
end
end NaturalCoherence.PiTransfer

