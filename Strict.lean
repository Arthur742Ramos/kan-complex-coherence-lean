module

public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import NaturalCoherence.DiscreteMapping
public import NaturalCoherence.PresheafEvaluation
public import DiscLoop

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
abbrev Kan : ObjectProperty SSet.{u} := fun X => KanComplex X
abbrev K := Kan.{u}.FullSubcategory
abbrev Q := SimplicialNerve K.{u}
abbrev D (T : Type u) : K.{u} := ⟨disc T, by change KanComplex _; infer_instance⟩

abbrev J (n : ℕ) := ULift.{u} (Fin (n+1))
abbrev Thick (n : ℕ) := SimplicialThickening (J.{u} n)
abbrev Simplex (n : ℕ) := EnrichedFunctor SSet.{u} (Thick.{u} n) K.{u}
variable {n : ℕ}
def straight (F : ComposableArrows K.{u} n) : Simplex.{u} n where
  obj i := F.obj i.as.down
  map i j := {
    app m := ↾fun z =>
      (eHomEquiv SSet (F.map (homOfLE (show i.as.down ≤ j.as.down from
        (show SimplicialThickening.Path i.as j.as from (show ComposableArrows (i ⟶ j) m.unop.len from z).obj 0).le)))).app m
          (PUnit.unit)
    naturality := by
      intro m k f
      apply ConcreteCategory.hom_ext; intro z
      let a : i.as.down ≤ j.as.down :=
        (show SimplicialThickening.Path i.as j.as from (show ComposableArrows (i ⟶ j) m.unop.len from z).obj 0).le
      exact (eHomEquiv SSet (F.map (homOfLE a))).naturality_apply f PUnit.unit }
  map_id i := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    change (eHomEquiv SSet (F.map (𝟙 i.as.down))).app m PUnit.unit = _
    rw [CategoryTheory.Functor.map_id,eHomEquiv_id]
    rfl
  map_comp i j k := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    have a : i.as.down ≤ j.as.down :=
      (show SimplicialThickening.Path i.as j.as from (show ComposableArrows (i ⟶ j) m.unop.len from z.1).obj 0).le
    have b : j.as.down ≤ k.as.down :=
      (show SimplicialThickening.Path j.as k.as from (show ComposableArrows (j ⟶ k) m.unop.len from z.2).obj 0).le
    change (eHomEquiv SSet (F.map (homOfLE a ≫ homOfLE b))).app m PUnit.unit = _
    rw [CategoryTheory.Functor.map_comp,eHomEquiv_comp]
    rfl

def embed : nerve K.{u} ⟶ Q.{u} where
  app m := ↾fun F => straight (n := m.unop.len) F
  naturality := by
    intro a b f
    apply ConcreteCategory.hom_ext; intro F
    refine EnrichedFunctor.ext _ (fun i => rfl) ?_
    intro i j
    erw [eqToHom_refl,Category.comp_id]
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    rfl
end
end NaturalCoherence.Actual

