module

public import Arrows

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
open QuasiCore
variable {T : Type u}
lemma liftMap (m : SimplexCategoryᵒᵖ) (s : (LMap Q (v T) (v T)).obj m) :
    ∃ b : (LMap (nerve K) (a T) (a T)).obj m, (lmapMap embed (a T) (a T)).app m b = s := by
  let z : Q _⦋m.unop.len+1⦌ := s.val
  have h (i : Fin (m.unop.len+2)) : Q.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len+1⦌ i).op z = v T := by
    induction i using Fin.cases with
    | zero => exact s.property.1
    | succ j =>
      have e : SimplexCategory.const ⦋0⦌ ⦋m.unop.len+1⦌ j.succ =
          SimplexCategory.const ⦋0⦌ m.unop j ≫ SimplexCategory.δ 0 := by
        ext k
        change j.succ.val = ((0 : Fin (m.unop.len+2)).succAbove j).val
        rw [Fin.succAbove_zero]
      rw [e,op_comp,Functor.map_comp,types_comp_apply]
      have t : Q.map (SimplexCategory.δ 0).op z = Q.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (v T) := s.property.2
      rw [t,← Functor.map_comp_apply,← op_comp,toZero_eq (SimplexCategory.const ⦋0⦌ m.unop j ≫ SimplexCategory.const m.unop ⦋0⦌ 0) (𝟙 ⦋0⦌)]
      simp
  obtain ⟨b,hb⟩ := liftSimplex z h
  refine ⟨⟨b,inject _ ?_,inject _ ?_⟩,Subtype.ext hb⟩
  · exact ((embed.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋m.unop.len+1⦌ 0).op b).trans
      (congrArg (Q.map _) hb)).trans s.property.1
  · exact (((embed.naturality_apply (SimplexCategory.δ 0).op b).trans
      (congrArg (Q.map _) hb)).trans s.property.2).trans
        (embed.naturality_apply (SimplexCategory.const m.unop ⦋0⦌ 0).op (a T)).symm

lemma first (m : SimplexCategory) :
    Function.Injective ((M T).map (SimplexCategory.const ⦋0⦌ m 0).op) := by
  let i := (SimplexCategory.const ⦋0⦌ m 0).op
  let u := lmapMap (core Q).ι (w T) (w T)
  let j := lmapMap embed (a T) (a T)
  haveI : Mono embed.{u} := (NatTrans.mono_iff_mono_app _).mpr (fun n => (mono_iff_injective _).mpr (inject n))
  have ui := lmapMap_mono (core Q).ι (w T) (w T)
  have ji := lmapMap_mono embed (a T) (a T)
  intro s t e
  apply (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app u).mp ui (op m))
  obtain ⟨x,hx⟩ := liftMap (T := T) (op m) (u.app _ s)
  obtain ⟨y,hy⟩ := liftMap (T := T) (op m) (u.app _ t)
  change j.app _ x = u.app _ s at hx
  change j.app _ y = u.app _ t at hy
  rw [← hx,← hy]
  apply congrArg
  apply PiTransfer.first_mono m
  apply (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app j).mp ji (op ⦋0⦌))
  rw [j.naturality_apply i x,j.naturality_apply i y,hx,hy]
  exact (u.naturality_apply i s).symm.trans ((congrArg (u.app (op ⦋0⦌)) e).trans (u.naturality_apply i t))

end
end NaturalCoherence.Actual

