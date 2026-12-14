module

public import IndexedPair
public import Mathlib.CategoryTheory.Localization.Predicate

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.Localized
open SpaceWeakMaps PresheafKleisli QuasiCore PresheafEvaluation SSet.HomotopyCategory
noncomputable section
universe u
variable {Q : SSet.{u+1}} (q : nerve SSet.{u} ⟶ Q)

def induced : SSet.{u} ⥤ Q.HomotopyCategory where
  obj X := SSet.HomotopyCategory.mk (q.app _ (nerveEquiv.symm X))
  map f := homMk ((nerve.edgeMk f).map q)
  map_id X := by erw [nerve.edgeMk_id,Edge.map_id,homMk_id]
  map_comp f g := by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (homMk_comp_homMk (c.map q)).symm

def weak : MorphismProperty SSet.{u} := fun _ _ f => Test f
def pi : SSet.{u} ⥤ Type u where
  obj X := π₀ X
  map f := ↾(mapπ₀ f)
  map_id X := ConcreteCategory.hom_ext _ _ (fun x => mapπ₀_id_apply x)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => mapπ₀_comp_apply f g x)
lemma inverts : weak.{u}.IsInvertedBy pi := by
  intro X Y f hf
  rw [isIso_iff_bijective]
  exact components_of_test f hf

def d : DiscSpaces.{u} ⥤ SSet.{u} where
  obj T := disc T.of
  map f := discMap f.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma faithful [(induced q).IsLocalization weak] {T U : DiscSpaces.{u}} (f g : T ⟶ U)
    (h : (induced q).map (d.map f) = (induced q).map (d.map g)) : f = g := by
  let e := Localization.fac pi inverts (induced q)
  have eq : pi.map (d.map f) = pi.map (d.map g) := by
    rw [← cancel_epi (e.hom.app (d.obj T)),← e.hom.naturality,← e.hom.naturality]
    simp only [Functor.comp_map,h]
  apply Core.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  exact disc_eq_of_π₀_eq (ConcreteCategory.congr_hom eq (π₀.mk (X := disc T.of) x))
end
end NaturalCoherence.Localized

