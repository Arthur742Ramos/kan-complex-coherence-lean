module

public import NaturalCoherence.BareOrdinary

@[expose] public section


open CategoryTheory SSet
universe u
namespace NaturalCoherence

/-- The natural extension criterion needs no initial monomorphism assumption.
The conclusion itself forces the shape map to be a split mono. -/
theorem ordinary_extension_iff {A B : SSet.{u}} (i : A ⟶ B) :
    (∃ ω : BareOrdNatOp A B, ∀ (X : SSet.{u}) [KanComplex X] (x : A ⟶ X),
      i ≫ ω.op X x = x) ↔ ∃ r : B ⟶ A, i ≫ r = 𝟙 A := by
  constructor
  · rintro ⟨ω,h⟩
    obtain ⟨r,hr⟩ := ω.toOrd.exists_factor
    refine ⟨r, (cancel_mono (unit A)).1 ?_⟩
    rw [Category.assoc, ← hr, Category.id_comp]
    exact @h (free A).X (ChosenKan.kanComplex _) (unit A)
  · rintro ⟨r,hr⟩
    exact ⟨BareOrdNatOp.ofHom r, fun X _ x => by
      change i ≫ r ≫ x = x
      rw [← Category.assoc, hr, Category.id_comp]⟩

end NaturalCoherence
