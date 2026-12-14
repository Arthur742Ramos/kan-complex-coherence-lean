module

public import PinchedEdges

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Simplicial
namespace NaturalCoherence.PinchedLocal
open Pinched GeometricTrackClasses
noncomputable section
variable {K : KanComplex} {a b : K.Obj}
variable {x y z : (M K a b) _⦋0⦌}
open SSet.FundamentalGroupoid


abbrev Faces (f : E x y) (g : E y z) (h : E x z) :=
  K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle (cell g).toTriangle
    (cell h).toTriangle (cell f).toTriangle

def tet {f : E x y} {g : E y z} {h : E x z} (t : SSet.Edge.CompStruct f g h) :
    Faces f g h where
  simplex := val t.simplex
  face0 := ((S K a b).ordinaryDegree 2 t.simplex).property.2.trans (constant_two_eq_reflPath2 K b)
  face1 := (δ 0 t.simplex).symm.trans (congrArg val t.d₀)
  face2 := (δ 1 t.simplex).symm.trans (congrArg val t.d₁)
  face3 := (δ 2 t.simplex).symm.trans (congrArg val t.d₂)

theorem law {f : E x y} {g : E y z} {h : E x z} (t : Faces f g h) :
    homMk f ≫ homMk g = homMk h := by
  have he : firstVertex K.toSimplicialSet 3 t.simplex = a := by
    rw [← firstVertex_face K.toSimplicialSet 2 t.simplex (i := 2) (by omega) (by omega), t.face2]
    exact (edge K (cell h)).simplex.property.1
  let w : Cell K.toSimplicialSet a b 2 :=
    ⟨t.simplex, he, t.face0.trans (constant_two_eq_reflPath2 K b).symm⟩
  obtain ⟨s,hs⟩ := ((S K a b).ordinaryDegree 2).surjective w
  have e : val s = t.simplex := congrArg Subtype.val hs
  apply SSet.Edge.CompStruct.homMk_comp
  refine SSet.Edge.CompStruct.mk s (inj ?_) (inj ?_) (inj ?_)
  · exact (δ 2 s).trans ((congrArg (K.face 2 3) e).trans t.face3)
  · exact (δ 0 s).trans ((congrArg (K.face 2 1) e).trans t.face1)
  · exact (δ 1 s).trans ((congrArg (K.face 2 2) e).trans t.face2)
end
end NaturalCoherence.PinchedLocal
