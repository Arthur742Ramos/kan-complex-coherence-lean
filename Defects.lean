module

public import NaturalCoherence.Labelled
public import NaturalCoherence.WordRoutes

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda.ExtensionalKan EqualDuration.Unital
namespace NaturalCoherence.AppendixA.Labelled
noncomputable section
variable {K : KanComplex} {a b c d e : K.Obj}
    (x : Expr K a b) (y : Expr K b c) (z : Expr K c d) (s : Expr K d e)

def splitWord {p : Expr K a c} (h : word (.node x y) = word p) :=
  split (Classical.choice (routes_iff.mpr h))
theorem split_eq {p : Expr K a c} (f g : Route (.node x y) p) : split f = split g := by
  unfold split
  rw [join_independent f g]

theorem compNormal :
    ξ (.id (.node x y)) (K.compTriangle (edge x) (edge y)) = 𝟙 _ :=
  (normalized_iff _ _).mpr (composition x y)
theorem sourceNormal :
    ξ (.unitL x) (K.sourceDegenerateTriangle (edge x)) = 𝟙 _ :=
  (normalized_iff _ _).mpr (sourceUnit x)
theorem routeNormal {x w : Expr K a b} (l : Route x w) :
    ξ (.trans (.unitR x) l) (selected l).toTriangle = 𝟙 _ :=
  (normalized_iff _ _).mpr (structural l)

theorem vNormal :
    ξ (.symm (.assoc x y z)) (K.assocTriangle (edge x) (edge y) (edge z)) = 𝟙 _ :=
  (propagate (.id (.node x y)) (.id (.node y z)) (.id (.node (.node x y) z))
    (.symm (.assoc x y z)) (K.assocTriangleFillerTetrahedron (edge x) (edge y) (edge z))).2.2.2
      (compNormal x y) (compNormal y z) (compNormal (.node x y) z)
theorem wNormal :
    ξ (.assoc x y z) (K.whiskerLeftCompTriangle (edge x) (edge y) (edge z)) = 𝟙 _ :=
  (propagate (.id (.node x y)) (.id (.node y z)) (.assoc x y z) (.id (.node x (.node y z)))
    (K.whiskerLeftCompTriangleFillerTetrahedron (edge x) (edge y) (edge z))).2.2.1
      (compNormal x y) (compNormal y z) (compNormal x (.node y z))

theorem uNormal :
    ξ (.left (.symm (.assoc x y z)) s)
      (K.whiskerRightTriangle (K.associatorPath2 (edge x) (edge y) (edge z)) (edge s)) = 𝟙 _ :=
  (propagate (.trans (.unitR (.node x (.node y z))) (.symm (.assoc x y z)))
    (.unitL s) (.id (.node (.node (.node x y) z) s)) (.left (.symm (.assoc x y z)) s)
    (K.whiskerRightTriangleFillerTetrahedron (K.associatorPath2 (edge x) (edge y) (edge z))
      (edge s))).2.2.2 (routeNormal (.symm (.assoc x y z))) (sourceNormal s)
      (compNormal (.node (.node x y) z) s)

variable (f : Route (.node x (.node y (.node z s))) (.node (.node (.node x y) z) s))
theorem outerNormal :
    ξ f (K.pentagonRightBackTriangle (edge x) (edge y) (edge z) (edge s)) = 𝟙 _ :=
  (propagate (.id (.node x y)) (.id (.node y (.node z s))) (.symm (.assoc (.node x y) z s)) f
    (K.pentagonRightBackFillerTetrahedron (edge x) (edge y) (edge z) (edge s))).2.2.2
    (compNormal x y) (compNormal y (.node z s)) (vNormal (.node x y) z s)
theorem innerNormal :
    ξ f (K.pentagonInnerBackTriangle (edge x) (edge y) (edge z) (edge s)) = 𝟙 _ :=
  (propagate (.id (.node x (.node y z))) (.assoc y z s) (.left (.symm (.assoc x y z)) s) f
    (K.pentagonInnerBackFillerTetrahedron (edge x) (edge y) (edge z) (edge s))).2.2.2
    (compNormal x (.node y z)) (wNormal y z s) (uNormal x y z s)
end
end NaturalCoherence.AppendixA.Labelled
