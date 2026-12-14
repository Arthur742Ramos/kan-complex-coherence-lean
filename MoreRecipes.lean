module

public import RecipesAudit

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.RecipeAudit
variable (K : KanComplex) {a b c d e : K.Obj}
theorem composite (p : K.PathSpace a b) (q : K.PathSpace b c) :
    K.face 1 0 (K.compTriangle p q).simplex = q.simplex ∧
    K.face 1 1 (K.compTriangle p q).simplex = (K.compPath p q).simplex ∧
    K.face 1 2 (K.compTriangle p q).simplex = p.simplex :=
  ⟨(K.compTriangle p q).face0,(K.compTriangle p q).face1,(K.compTriangle p q).face2⟩

theorem comparison {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (t : K.Triangle p m q) (u : K.Triangle p n q) :
    K.face 2 0 (K.triangleComparisonTetrahedron t u).simplex = (K.reflPath2 q).simplex ∧
    K.face 2 1 (K.triangleComparisonTetrahedron t u).simplex = (K.trianglePath2 t u).simplex ∧
    K.face 2 2 (K.triangleComparisonTetrahedron t u).simplex = u.simplex ∧
    K.face 2 3 (K.triangleComparisonTetrahedron t u).simplex = t.simplex :=
  ⟨(K.triangleComparisonTetrahedron t u).face0,(K.triangleComparisonTetrahedron t u).face1,
   (K.triangleComparisonTetrahedron t u).face2,(K.triangleComparisonTetrahedron t u).face3⟩

theorem vertical {p q r : K.PathSpace a b} (f : K.Path2 p q) (g : K.Path2 q r) :
    K.face 2 2 (K.transFillerTetrahedron f g).simplex = (K.transPath2 f g).simplex ∧
    K.face 2 1 (K.symmTetrahedron f).simplex = (K.symmPath2 f).simplex :=
  ⟨(K.transFillerTetrahedron f g).face2,(K.symmTetrahedron f).face1⟩
end NaturalCoherence.RecipeAudit
