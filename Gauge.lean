module

public import AutomaticCoherence.EqualDurationUnitalDecorated
public import AutomaticCoherence.NativeGeometricFillerTrees

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
open GeometricTrack GeometricTrackClasses FillerTrees
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

def tree : ∀ {a b : K.Obj}, Expr K a b → Tree K a b
  | a,_,.unit => .leaf (K.reflPath a)
  | _,_,.leaf p => .leaf p
  | _,_,.node L R => .node (tree L) (tree R)

lemma same (T : Expr K a b) : path T = geom (tree T) := by
  induction T with
  | unit => exact (K.realizedRefl _).symm
  | leaf p => rfl
  | node L R h k => simp only [path,tree,geom,h,k]

def coord (F : NewFillers K) (T : Expr K a b) :
    PObj (uniform T) ⟶ PObj (K.realizedEdge (eval F (tree T))) :=
  (classOf (referenceTrack T) ≫ eqToHom (congrArg PObj (same T))) ≫ v F (tree T)

theorem comparison (F G : NewFillers K) (T : Expr K a b) :
    classOf (K.realizedPath2 (kappa F G (tree T))) =
      Groupoid.inv (coord F T) ≫ coord G T :=
  kappa_transport_after_common_reference F G _ _

theorem cocycle (F G H C : NewFillers K) (T : Expr K a b) :
    Nonempty (K.Path3
      (C.path2Back (C.model.transPath2 (C.path2 (kappa F G (tree T))) (C.path2 (kappa G H (tree T)))))
      (kappa F H (tree T))) := kappa_cocycle F G H C _

def transport (F : NewFillers K) {T U : Expr K a b} (D : Decorated T U) :
    PObj (K.realizedEdge (eval F (tree T))) ⟶ PObj (K.realizedEdge (eval F (tree U))) :=
  Groupoid.inv (coord F T) ≫ timedDecorated D ≫ coord F U

theorem intertwine (F G : NewFillers K) {T U : Expr K a b} (D : Decorated T U) :
    transport F D ≫ classOf (K.realizedPath2 (kappa F G (tree U))) =
      classOf (K.realizedPath2 (kappa F G (tree T))) ≫ transport G D := by
  unfold transport
  rw [comparison,comparison,Category.assoc,Category.assoc,← Category.assoc (coord F U),
    Groupoid.comp_inv,Category.id_comp,Category.assoc,← Category.assoc (coord G T),
    Groupoid.comp_inv,Category.id_comp]
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
