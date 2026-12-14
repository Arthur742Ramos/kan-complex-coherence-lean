module

public import NaturalCoherence.Recipes
public import AutomaticCoherence.NativeGeometricLocalEquivalence
public import AutomaticCoherence.NativeGeometricVerticalBoundary
public import AutomaticCoherence.NativeOrdinaryKan
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedKan

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Simplicial
namespace NaturalCoherence.PinchedLocal
open Pinched GeometricTrackClasses
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

abbrev S (K : KanComplex) (a b : K.Obj) := (kan K a b).toSimplicialSet
abbrev M (K : KanComplex) (a b : K.Obj) := (S K a b).ordinary
def V (K : KanComplex) (a b : K.Obj) : (M K a b) _⦋0⦌ ≃ K.PathSpace a b :=
  ((S K a b).ordinaryDegree 0).trans ⟨fromVertex K,vertex K,vertex_fromVertex K,fromVertex_vertex K⟩
variable {x y z : (M K a b) _⦋0⦌}
abbrev P (x : (M K a b) _⦋0⦌) := V K a b x
abbrev E (x y : (M K a b) _⦋0⦌) := (M K a b).Edge x y
def val {n : ℕ} (s : (M K a b) _⦋n⦌) : K.Simplex (n+1) :=
  ((S K a b).ordinaryDegree n s).val
lemma inj {n : ℕ} : Function.Injective (val (K := K) (a := a) (b := b) (n := n)) :=
  fun _ _ h => ((S K a b).ordinaryDegree n).injective (Subtype.ext h)
lemma δ {n : ℕ} (i : Fin (n+2)) (s : (M K a b) _⦋n+1⦌) :
    val ((M K a b).δ i s) = K.face (n+1) (i.val+1) (val s) := by
  have h := (S K a b).ordinary_face n i s
  exact (congrArg (fun t : Cell K.toSimplicialSet a b n => t.val) h).trans
    (face_val _ _ _ _ _ _ (by omega))
def cell (f : E x y) : K.Path2 (P x) (P y) where
  simplex := val f.edge
  face0 := ((S K a b).ordinaryDegree 1 f.edge).property.2
  face1 := (δ (n := 0) 0 f.edge).symm.trans (congrArg val f.tgt_eq)
  face2 := (δ (n := 0) 1 f.edge).symm.trans (congrArg val f.src_eq)
lemma onto (η : K.Path2 (P x) (P y)) : ∃ f : E x y, cell f = η := by
  let w := (edge K η).simplex
  obtain ⟨s,hs⟩ := ((S K a b).ordinaryDegree 1).surjective w
  have e : val s = η.simplex := congrArg Subtype.val hs
  refine ⟨SSet.Edge.mk s (inj ?_) (inj ?_),?_⟩
  · exact (δ 1 s).trans ((congrArg (K.face 1 2) e).trans η.face2)
  · exact (δ 0 s).trans ((congrArg (K.face 1 1) e).trans η.face1)
  · exact NKan.path2_ext e
lemma cell_id (x : (M K a b) _⦋0⦌) : cell (SSet.Edge.id x) = K.reflPath2 (P x) := by
  apply NKan.path2_ext
  exact (congrArg (fun t : Cell K.toSimplicialSet a b 1 => t.val)
    ((S K a b).ordinary_degen 0 0 x)).trans (reflEdge_val K (P x))
end
end NaturalCoherence.PinchedLocal
