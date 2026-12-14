module

public import Slice
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory
namespace NaturalCoherence.PiTransfer
noncomputable section
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {F G : C ⥤ D} (α : F ⟶ G)
def cylinder : nerve C ⊗ Δ[1] ⟶ nerve D where
  app n := ↾fun x => ((SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor.prod'
    (show ComposableArrows C n.unop.len from x.1)) ⋙
      CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ α)
  naturality := by intros; apply ConcreteCategory.hom_ext; intro x; rfl

def nerveSlide : SSet.Homotopy (nerveMap F) (nerveMap G) := by
  refine HomotopyDiagonal.mkHomotopy (cylinder α) ?_ ?_
  · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change 𝟙 _ ≫ F.map ((show ComposableArrows C n.unop.len from x).map f) =
      𝟙 _ ≫ F.map ((show ComposableArrows C n.unop.len from x).map f) ≫ 𝟙 _
    simp
  · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change 𝟙 _ ≫ G.map ((show ComposableArrows C n.unop.len from x).map f) =
      𝟙 _ ≫ G.map ((show ComposableArrows C n.unop.len from x).map f) ≫ 𝟙 _
    simp
end
end NaturalCoherence.PiTransfer

