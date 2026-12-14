module

public import PairSimple

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
namespace NaturalCoherence.Actual
open QuasiCore
noncomputable section
universe u
variable {A B : SSet.{u}}
def move (i : A ≅ B) (x : A _⦋0⦌) :
    LMap A x x ≅ LMap B (i.hom.app _ x) (i.hom.app _ x) := by
  let f := lmapMap i.hom x x
  haveI : ∀ m, IsIso (f.app m) := by
    intro m
    rw [isIso_iff_bijective]
    constructor
    · intro a b h
      exact Subtype.ext ((i.app (op ⦋m.unop.len+1⦌)).toEquiv.injective (congrArg Subtype.val h))
    · intro b
      have h := lmapMap_aux i.inv _ _ m.unop b.val b.property.1 b.property.2
      have e : i.inv.app _ (i.hom.app _ x) = x := (i.app _).hom_inv_id_apply x
      rw [e] at h
      refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
      change (i.inv ≫ i.hom).app (op ⦋m.unop.len+1⦌) b.val = b.val
      rw [i.inv_hom_id]
      rfl
  letI := NatIso.isIso_of_isIso_app f
  exact asIso f
end
end NaturalCoherence.Actual
