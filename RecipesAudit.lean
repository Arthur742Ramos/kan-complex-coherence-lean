module

public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.RecipeAudit
variable (K : KanComplex) {x a b c d : K.Obj}
theorem left {p q : K.PathSpace a b} (r : K.PathSpace x a) (η : K.Path2 p q) :
    K.face 2 1 (K.whiskerLeftTetrahedron r η).simplex = (K.whiskerLeftPath2 r η).simplex :=
  (K.whiskerLeftTetrahedron r η).face1
theorem right {p q : K.PathSpace a b} (η : K.Path2 p q) (r : K.PathSpace b c) :
    K.face 2 2 (K.whiskerRightTriangleFillerTetrahedron η r).simplex = (K.whiskerRightTriangle η r).simplex ∧
    K.face 2 3 (K.whiskerRightTriangleFillerTetrahedron η r).simplex = (K.symmPath2 η).simplex ∧
    K.whiskerRightPath2 η r = K.trianglePath2 (K.whiskerRightTriangle η r) (K.compTriangle q r) :=
  ⟨(K.whiskerRightTriangleFillerTetrahedron η r).face2,
    (K.whiskerRightTriangleFillerTetrahedron η r).face3,rfl⟩
theorem assoc (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.face 2 2 (K.assocTriangleFillerTetrahedron p q r).simplex = (K.assocTriangle p q r).simplex ∧
    K.associatorPath2 p q r = K.trianglePath2 (K.assocTriangle p q r) (K.compTriangle p (K.compPath q r)) :=
  ⟨(K.assocTriangleFillerTetrahedron p q r).face2,rfl⟩
theorem units (p : K.PathSpace a b) :
    K.face 2 2 (K.leftUnitorTetrahedron p).simplex = K.degen 1 0 p.simplex ∧
    K.face 2 2 (K.rightUnitorTetrahedron p).simplex = K.degen 1 1 p.simplex ∧
    K.face 2 1 (K.leftUnitorTetrahedron p).simplex = (K.leftUnitorPath2 p).simplex ∧
    K.face 2 1 (K.rightUnitorTetrahedron p).simplex = (K.rightUnitorPath2 p).simplex :=
  ⟨(K.leftUnitorTetrahedron p).face2,(K.rightUnitorTetrahedron p).face2,
    (K.leftUnitorTetrahedron p).face1,(K.rightUnitorTetrahedron p).face1⟩
end NaturalCoherence.RecipeAudit
