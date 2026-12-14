module

public import Strict

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
def I (i : Fin (n+1)) : Thick.{u} n := ⟨⟨i⟩⟩
def longest : Fin (n+1) ⥤ Thick.{u} n where
  obj i := I i
  map {i j} f := {
    I := Set.Icc (I i).as (I j).as
    left := ⟨le_rfl,(show i ≤ j from leOfHom f)⟩
    right := ⟨(show i ≤ j from leOfHom f),le_rfl⟩
    left_le _ h := h.1
    le_right _ h := h.2 }
  map_id i := by
    apply SimplicialThickening.Path.ext
    exact Set.Icc_self _
  map_comp {i j k} f g := by
    apply SimplicialThickening.Path.ext
    ext x
    change (I i).as ≤ x ∧ x ≤ (I k).as ↔ ((I i).as ≤ x ∧ x ≤ (I j).as) ∨ ((I j).as ≤ x ∧ x ≤ (I k).as)
    constructor
    · intro h
      exact (le_total x (I j).as).imp (fun e => ⟨h.1,e⟩) (fun e => ⟨e,h.2⟩)
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ((show j ≤ k from leOfHom g))⟩
      · exact ⟨le_trans (show (I i).as ≤ (I j).as from (show i ≤ j from leOfHom f)) h.1,h.2⟩

def read (F : Simplex.{u} n) : ComposableArrows K.{u} n :=
  longest ⋙ ForgetEnrichment.equivInverse SSet _ ⋙ F.forget ⋙ ForgetEnrichment.equivFunctor SSet _

lemma read_map (F : Simplex.{u} n) {i j : Fin (n+1)} (f : i ⟶ j) :
    eHomEquiv SSet ((read F).map f) =
      eHomEquiv SSet (longest.map f) ≫ F.map (I i) (I j) := by
  exact Equiv.apply_symm_apply _ _

lemma left (F : ComposableArrows K.{u} n) : read (straight F) = F := by
  refine CategoryTheory.Functor.ext (fun i => rfl) ?_
  intro i j f
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  apply (eHomEquiv SSet).injective
  erw [read_map]



end
end NaturalCoherence.Actual

