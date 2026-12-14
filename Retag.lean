module

public import Gauge

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
open GeometricTrack GeometricTrackClasses FillerTrees
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

variable (F : NewFillers K)
def tag : ∀ {a b : K.Obj}, Expr K a b → Expr F.model a b
  | _,_,.unit => .unit
  | _,_,.leaf p => .leaf (F.path p)
  | _,_,.node L R => .node (tag L) (tag R)
def route : ∀ {a b : K.Obj} {T U : Expr K a b}, Route T U → Route (tag F T) (tag F U)
  | _,_,_,_,.id T => .id (tag F T)
  | _,_,_,_,.trans R S => .trans (route R) (route S)
  | _,_,_,_,.symm R => .symm (route R)
  | _,_,_,_,.assoc L M N => .assoc (tag F L) (tag F M) (tag F N)
  | _,_,_,_,.left R T => .left (route R) (tag F T)
  | _,_,_,_,.right T R => .right (tag F T) (route R)
  | _,_,_,_,.unitL T => .unitL (tag F T)
  | _,_,_,_,.unitR T => .unitR (tag F T)
def action : ∀ {a b : K.Obj} {T U : Expr K a b}, Action T U → Action (tag F T) (tag F U)
  | _,_,_,_,.unit => .unit
  | _,_,_,_,.leaf η => .leaf (F.path2 η)
  | _,_,_,_,.node A B => .node (action A) (action B)
def decorate {T U : Expr K a b} : Decorated T U → Decorated (tag F T) (tag F U)
  | .structural R => .structural (route F R)
  | .leaves A => .leaves (action F A)
  | .trans D E => .trans (decorate D) (decorate E)

lemma tagPath (T : Expr K a b) : path (tag F T) = path T := by
  induction T with
  | unit | leaf => rfl
  | node L R h k => simp only [tag,path,h,k]; rfl

lemma tagEdge (T : Expr K a b) : F.pathBack (edge (tag F T)) = eval F (tree T) := by
  induction T with
  | unit | leaf => rfl
  | node L R h k =>
    simp only [tree,FillerTrees.eval,← h,← k]; rfl

lemma tagAmbient {T U : Expr K a b} (R : Route T U) :
    HEq (ambient (route F R)) (ambient R) := by
  induction R <;> simp only [route,ambient] <;> congr 1 <;> first | apply tagPath | assumption | rfl | (congr 1; apply tagPath)

lemma tagAction {T U : Expr K a b} (A : Action T U) :
    HEq (geomAction (action F A)) (geomAction A) := by
  induction A with
  | unit | leaf => rfl
  | node A B h k => simp only [action,geomAction]; congr 1 <;> first | apply tagPath | assumption | rfl
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
