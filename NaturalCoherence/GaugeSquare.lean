module

public import AutomaticCoherence.NativeGeometricFillerRoutes

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
open GeometricTrackClasses
variable {K : KanComplex} {a b c : K.Obj}
  {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}

def productCell (F : NewFillers K) (x : K.Path2 p p') (y : K.Path2 q q') :
    K.Path2 (eval F (.node (.leaf p) (.leaf q))) (eval F (.node (.leaf p') (.leaf q'))) :=
  F.path2Back (F.model.transPath2 (F.model.whiskerRightPath2 (F.path2 x) (F.path q))
    (F.model.whiskerLeftPath2 (F.path p') (F.path2 y)))

theorem product_transport (F : NewFillers K) (x : K.Path2 p p') (y : K.Path2 q q') :
    classOf (K.realizedTriangleHomotopy (triangle F p q)) ≫
      classOf (K.realizedPath2 (productCell F x y)) =
      horizontal (classOf (K.realizedPath2 x)) (classOf (K.realizedPath2 y)) ≫
      classOf (K.realizedTriangleHomotopy (triangle F p' q')) :=
  F.model.realized_horizontal_transport (F.path2 x) (F.path2 y)

private lemma square {D : Type*} [Groupoid D] {a b c d e f : D}
    {i : a ⟶ b} {j : a ⟶ c} {k : d ⟶ e} {l : d ⟶ f}
    {h : a ⟶ d} {u : b ⟶ e} {v : c ⟶ f} {x : b ⟶ c} {y : e ⟶ f}
    (hu : i ≫ u = h ≫ k) (hv : j ≫ v = h ≫ l)
    (hx : x = Groupoid.inv i ≫ j) (hy : y = Groupoid.inv k ≫ l) :
    u ≫ y = x ≫ v := by
  rw [hx, hy]
  apply (cancel_epi i).mp
  rw [← Category.assoc, hu, Category.assoc, ← Category.assoc k, Groupoid.comp_inv,
    Category.id_comp, ← Category.assoc, ← Category.assoc, Groupoid.comp_inv,
    Category.id_comp, hv]

set_option maxHeartbeats 900000 in
/-- Binary pseudofunctor square. For the functor F → G the constraint has order G,F. -/
theorem binary_square (F G : NewFillers K) (x : K.Path2 p p') (y : K.Path2 q q') :
    Nonempty (K.Path3
      (K.transPath2 (productCell G x y) (chi G F p' q'))
      (K.transPath2 (chi G F p q) (productCell F x y))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  erw [← (classOf_eq_iff _ _).mpr (K.realized_vertical_transport (productCell G x y) (chi G F p' q')),
      ← (classOf_eq_iff _ _).mpr (K.realized_vertical_transport (chi G F p q) _),
      classOf_trans, classOf_trans]
  exact square (product_transport G x y) (product_transport F x y)
    (chi_transport G F p q) (chi_transport G F p' q')
end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
