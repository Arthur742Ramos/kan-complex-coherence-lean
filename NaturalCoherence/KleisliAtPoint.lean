module

public import NaturalCoherence.SpaceWeakMaps
public import NaturalCoherence.PresheafKleisli
public import NaturalCoherence.JoyalCore
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

@[expose] public section


/-! The terminal Kleisli hom in the relative-category presentation of spaces.

We use the classification space construction: take the nerve of the category
of objects and weak equivalences and then a Kan replacement. The two diagram
variables are points, so objectwise weak transformations form exactly the
functor category Diagrams. The retraction to components is constructed on this
model, without a comparison hypothesis. No identification of an independently
constructed global Kleisli nerve with this presentation is assumed or proved.
-/

open CategoryTheory Simplicial SSet Opposite
universe u
namespace NaturalCoherence.SpaceWeakMaps
open QuasiCore PresheafKleisli
noncomputable section

lemma invertible {C : Type (u + 1)} [Groupoid.{u} C]
    {a b : (nerve C) _⦋0⦌} (e : (nerve C).Edge a b) : Nonempty e.InvStruct := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)
  obtain ⟨k⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)
  rw [nerve.edgeMk_id] at h k
  exact ⟨⟨nerve.edgeMk (inv f), h, k⟩⟩

abbrev pointHom : SSet.{u+1} := (free (nerve Diagrams.{u})).X

def incl : nerve DiscSpaces.{u} ⟶ pointHom.{u} :=
  nerveMap includeDiscrete ≫ unit _

def projectionToCore : nerve Diagrams.{u} ⟶ (core (nerve DiscSpaces.{u}) : SSet.{u+1}) where
  app n := ↾fun s => ⟨(nerveMap projectComponents).app n s, fun _ => invertible (Edge.mk' _)⟩
  naturality _ _ _ := by ext x; rfl

def truncation : pointHom.{u} ⟶ nerve DiscSpaces.{u} :=
  (lift (ChosenKan.ofKanComplex (core (nerve DiscSpaces.{u}) : SSet.{u+1}))
    projectionToCore).hom ≫ (core (nerve DiscSpaces.{u})).ι

theorem point_comparison :
    incl.{u} ≫ truncation = nerveMap (includeDiscrete ⋙ projectComponents) := by
  unfold incl truncation
  erw [Category.assoc, ← Category.assoc (unit _), unit_lift]
  rfl

/-- At the discrete pair the identity and the swap survive in the
classification space of all space-valued diagrams. -/
theorem terminal_hom_not_emptyOrContractible : ¬ EmptyOrContractible pointHom.{u} := by
  apply not_emptyOrContractible_of_detect truncation
    ((nerve.edgeMk (𝟙 two.{u})).map incl) ((nerve.edgeMk swapTwo.{u}).map incl)
  intro h
  let G := includeDiscrete.{u} ⋙ projectComponents
  have h1 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp incl truncation G
    point_comparison (𝟙 two.{u})
  have h2 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp incl truncation G
    point_comparison swapTwo.{u}
  have h3 : HEq (G.map (𝟙 two.{u})) (G.map swapTwo.{u}) := h1.symm.trans ((heq_of_eq h).trans h2)
  exact swapTwo_ne_id (G.map_injective (eq_of_heq h3)).symm

end
end NaturalCoherence.SpaceWeakMaps

