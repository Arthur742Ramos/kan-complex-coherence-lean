module

public import PinchedRep

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Simplicial
namespace NaturalCoherence.PinchedLocal
open Pinched GeometricTrackClasses
noncomputable section
variable {K : KanComplex} {a b : K.Obj}
variable {x y z : (M K a b) _⦋0⦌}
open SSet.FundamentalGroupoid

local instance localG : Groupoid (K.PathSpace a b) := localGroupoid K a b

def arrow (f : E x y) : P x ⟶ P y := VerticalClasses.ofPath2 K (cell f)

lemma arrow_comp {f : E x y} {g : E y z} {h : E x z} (t : SSet.Edge.CompStruct f g h) :
    arrow f ≫ arrow g = arrow h := by
  change VerticalClasses.ofPath2 K (K.transPath2 (cell f) (cell g)) = VerticalClasses.ofPath2 K (cell h)
  apply (VerticalClasses.equal_iff_path3 K _ _).mpr
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  exact ((classOf_eq_iff _ _).mpr (K.realized_vertical_transport (cell f) (cell g))).symm.trans
    ((classOf_eq_iff _ _).mpr (K.realized_vertical_of_boundary _ _ _ (tet t)))

def read (K : KanComplex) (a b : K.Obj) :
    (M K a b).FundamentalGroupoid ⥤ K.PathSpace a b :=
  desc (V K a b) (fun f => arrow f) (fun h => arrow_comp h)

lemma read_map (f : E x y) : (read K a b).map (homMk f) = arrow f :=
  desc_map_homMk _ _ _ _

instance faithful : (read K a b).Faithful where
  map_injective := by
    intro u v f g h
    obtain ⟨x,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective u
    obtain ⟨y,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective v
    obtain ⟨f,rfl⟩ := represent f
    obtain ⟨g,rfl⟩ := represent g
    erw [read_map,read_map] at h
    obtain ⟨t⟩ := (VerticalClasses.equal_iff_path3 K (cell f) (cell g)).mp h
    exact equal t

instance full : (read K a b).Full where
  map_surjective := by
    intro u v m
    obtain ⟨x,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective u
    obtain ⟨y,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective v
    change VerticalClasses.Hom K (P x) (P y) at m
    induction m using Quotient.ind with | _ η =>
    obtain ⟨f,rfl⟩ := onto (x := x) (y := y) η
    exact ⟨homMk f, read_map f⟩

instance essential : (read K a b).EssSurj where
  mem_essImage p := by
    obtain ⟨x,rfl⟩ := (V K a b).surjective p
    exact ⟨SSet.FundamentalGroupoid.mk x,⟨Iso.refl _⟩⟩

def identify (K : KanComplex) (a b : K.Obj) :
    (M K a b).FundamentalGroupoid ≌ K.PathSpace a b := by
  letI : (read K a b).IsEquivalence := {}
  exact (read K a b).asEquivalence

def reflection (K : KanComplex) (a b : K.Obj) :
    (M K a b).FundamentalGroupoid ≌
      _root_.FundamentalGroupoid (Path (K.realizedVertex a) (K.realizedVertex b)) :=
  (identify K a b).trans (K.geometricLocalEquivalence a b)
theorem reflection_map (f : E x y) : (reflection K a b).functor.map (homMk f) =
    classOf (K.realizedPath2 (cell f)) := by
  change (K.geometricLocalFunctor a b).map ((read K a b).map (homMk f)) = _
  erw [read_map]
  rfl
end
end NaturalCoherence.PinchedLocal
