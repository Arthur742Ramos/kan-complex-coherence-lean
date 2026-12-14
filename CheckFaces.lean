module

public import NaturalCoherence.AppendixB
public import LeftPentagon

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan EqualDuration.Unital
namespace NaturalCoherence.CheckFaces
variable (K : KanComplex) {a b c d e : K.Obj}

theorem shells (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (selected (short (.leaf p) (.leaf q) (.leaf r) (.leaf s)))
      (selected (longLeft (.leaf p) (.leaf q) (.leaf r) (.leaf s)))) ↔
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) :=
  AppendixB.fixedShells_iff (K.pentagonInnerRightReflCandidateTetrahedron p q r s)
    (K.pentagonInnerBackComparisonTetrahedron p q r s)
    (K.pentagonRightBoundaryCoreTetrahedron p q r s)
    (K.pentagonStep123BoundaryCoreTetrahedron p q r s)

def row013 (x y z : K.Simplex 2) (i j k : K.Simplex 1) :=
  K.face 1 0 y = i ∧ K.face 1 0 x = i ∧ K.face 1 0 z = j ∧ K.face 1 2 x = j ∧
    K.face 1 1 z = k ∧ K.face 1 2 y = k
def row023 (x y z : K.Simplex 2) (i j k : K.Simplex 1) :=
  K.face 1 0 y = i ∧ K.face 1 1 x = i ∧ K.face 1 0 z = j ∧ K.face 1 2 x = j ∧
    K.face 1 2 z = k ∧ K.face 1 2 y = k
lemma known013 {l : K.PathSpace a b} {m : K.PathSpace a c} {n : K.PathSpace a d}
    {p : K.PathSpace b c} {q : K.PathSpace b d} {r : K.PathSpace c d}
    {x : K.Triangle p q r} {y : K.Triangle m n r} {w : K.Triangle l n q}
    {z : K.Triangle l m p} (_ : K.Tetrahedron x y w z) :
    row013 K x.simplex y.simplex z.simplex r.simplex p.simplex m.simplex :=
  ⟨y.face0,x.face0,z.face0,x.face2,z.face1,y.face2⟩
lemma known023 {l : K.PathSpace a b} {m : K.PathSpace a c} {n : K.PathSpace a d}
    {p : K.PathSpace b c} {q : K.PathSpace b d} {r : K.PathSpace c d}
    {x : K.Triangle p q r} {w : K.Triangle m n r} {y : K.Triangle l n q}
    {z : K.Triangle l m p} (_ : K.Tetrahedron x w y z) :
    row023 K x.simplex y.simplex z.simplex q.simplex p.simplex l.simplex :=
  ⟨y.face0,x.face1,z.face0,x.face2,z.face2,y.face2⟩

theorem table {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r)
    (l : K.PathSpace c a) (s : K.PathSpace b d) {m n : K.PathSpace a d}
    (u : K.Triangle p m s) (v : K.Triangle p n s) :
    let ε := (K.reflPath2 (K.reflPath b)).simplex
    let e := (K.reflPath b).simplex
    row013 K ε β.simplex α.simplex e e q.simplex ∧
    row023 K ε (K.reflPath2 p).simplex α.simplex e e p.simplex ∧
    row023 K (K.reflPath2 s).simplex v.simplex u.simplex s.simplex s.simplex p.simplex ∧
    row023 K α.simplex (K.compTriangle l q).simplex (K.compTriangle l p).simplex
      q.simplex p.simplex l.simplex ∧
    row013 K (K.sourceDegenerateTriangle s).simplex (K.compTriangle p s).simplex
      (K.symmPath2 α).simplex s.simplex e p.simplex ∧
    row013 K (K.compTriangle p s).simplex (K.compTriangle (K.compPath l p) s).simplex
      (K.compTriangle l p).simplex s.simplex p.simplex (K.compPath l p).simplex :=
  ⟨known013 K (K.transFillerTetrahedron α β), known023 K (K.symmTetrahedron α),
    known023 K (K.triangleComparisonTetrahedron u v),known023 K (K.whiskerLeftTetrahedron l α),
    known013 K (K.whiskerRightTriangleFillerTetrahedron α s),
    known013 K (K.assocTriangleFillerTetrahedron l p s)⟩
end NaturalCoherence.CheckFaces
