module

public import Retag

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
open GeometricTrack GeometricTrackClasses FillerTrees
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

variable (F : NewFillers K)
def step {a b c : K.Obj} {p : Path (K.realizedVertex a) (K.realizedVertex b)}
    {q : Path (K.realizedVertex b) (K.realizedVertex c)}
    (e : K.PathSpace a b) (f : K.PathSpace b c)
    (h : PObj p ⟶ PObj (K.realizedEdge e)) (k : PObj q ⟶ PObj (K.realizedEdge f)) :=
  horizontal h k ≫ classOf (K.realizedTriangleHomotopy (triangle F e f))
def d : ∀ {a b : K.Obj} (T : Expr K a b),
    PObj (path T) ⟶ PObj (K.realizedEdge (FillerTrees.eval F (tree T)))
  | a,_,.unit => eqToHom (congrArg PObj (K.realizedRefl a).symm)
  | _,_,.leaf p => 𝟙 _
  | _,_,.node L R => step F _ _ (d L) (d R)

lemma tagCoord (T : Expr K a b) : HEq (coordinates (tag F T)) (d F T) := by
  induction T with
  | unit | leaf => rfl
  | node L R h k =>
    change HEq (step F (p := path (K := F.model) (tag F L)) (q := path (K := F.model) (tag F R))
      (F.pathBack (edge (tag F L))) (F.pathBack (edge (tag F R)))
      (coordinates (K := F.model) (tag F L)) (coordinates (K := F.model) (tag F R)))
      (step F (FillerTrees.eval F (tree L)) (FillerTrees.eval F (tree R)) (d F L) (d F R))
    congr 1 <;> first | apply tagEdge | apply tagPath | assumption | rfl

lemma horizontalEq {X : Type*} [TopologicalSpace X] {x y z : X} {p p' : Path x y} {q q' : Path y z}
    (h : p = p') (k : q = q') :
    horizontal (eqToHom (congrArg PObj h)) (eqToHom (congrArg PObj k)) =
      eqToHom (congrArg PObj (congrArg₂ Path.trans h k)) := by
  subst p' q'
  exact horizontal_id _ _

lemma common (T : Expr K a b) :
    d F T = eqToHom (congrArg PObj (same T)) ≫ v F (tree T) := by
  induction T with
  | unit => simp only [d,tree,v]; erw [Category.comp_id]; rfl
  | leaf => simp only [d,tree,v]; erw [Category.comp_id]; rfl
  | node L R h k =>
    simp only [d,step,tree,v,h,k,horizontal_comp,Category.assoc]
    erw [horizontalEq (same L) (same R)]
    <;> rfl
lemma directed (G : NewFillers K) (T : Expr K a b) :
    classOf (K.realizedPath2 (kappa F G (tree T))) = Groupoid.inv (d F T) ≫ d G T := by
  rw [common,common]
  exact kappa_transport_after_common_reference F G _ _
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
