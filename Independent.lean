module

public import NaturalCoherence.Labelled

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrackClasses
namespace NaturalCoherence.Independent
variable (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b)
theorem left (l : K.Path2 (K.compPath (K.reflPath a) p) p)
    (t : K.Tetrahedron (K.reflPath2 p).toTriangle l.toTriangle
      (K.sourceDegenerateTriangle p) (K.compTriangle (K.reflPath a) p)) :
    classOf (K.realizedPath2 l) = classOf (K.realizedPath2 (K.leftUnitorPath2 p)) := by
  rw [K.realized_triangle_transport_of_tetrahedron _ _ _ t,
    K.realized_triangle_transport_of_tetrahedron _ _ _ (K.leftUnitorTetrahedron p)]
theorem right (r : K.Path2 (K.compPath p (K.reflPath b)) p)
    (t : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle r.toTriangle
      (K.reflPath2 p).toTriangle (K.compTriangle p (K.reflPath b))) :
    classOf (K.realizedPath2 r) = classOf (K.realizedPath2 (K.rightUnitorPath2 p)) := by
  rw [K.realized_triangle_transport_of_tetrahedron _ _ _ t,
    K.realized_triangle_transport_of_tetrahedron _ _ _ (K.rightUnitorTetrahedron p)]
end NaturalCoherence.Independent
