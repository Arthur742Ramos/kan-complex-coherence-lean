module

public import AutomaticCoherence.EqualDurationUnitalReference

@[expose] public section


namespace NaturalCoherence.AppendixA.Labelled
open HigherLambdaModel.Lambda.ExtensionalKan EqualDuration.Unital
variable {K : KanComplex} {a b : K.Obj} {x : Expr K a b}

/-- The ordered leaf sequence as a right-associated list ending in the
formal unit. A leaf is retained even when its value is degenerate. -/
def push : ∀ {a b c : K.Obj}, Expr K a b → Expr K b c → Expr K a c
  | _,_,_,.unit,t => t
  | _,_,_,.leaf e,t => .node (.leaf e) t
  | _,_,_,.node l r,t => push l (push r t)

def word (x : Expr K a b) := push x (.unit (a := b))

def pushRoute : ∀ {a b c : K.Obj} (s : Expr K a b) (t : Expr K b c),
    Route (.node s t) (push s t)
  | _,_,_,.unit,t => .unitL t
  | _,_,_,.leaf e,t => .id (.node (.leaf e) t)
  | _,_,_,.node l r,t => .trans (.assoc l r t)
      (.trans (.right l (pushRoute r t)) (pushRoute l (push r t)))

def wordRoute (x : Expr K a b) : Route x (word x) :=
  .trans (.symm (.unitR x)) (pushRoute x .unit)

def fromWord {w : Expr K a b} (e : word x = word w) : Route x w :=
  .trans (wordRoute x) (e.symm ▸ Route.symm (wordRoute w) : Route (word x) w)

theorem route_push {w : Expr K a b} (l : Route x w) :
    ∀ {c : K.Obj} (t : Expr K b c), push x t = push w t := by
  induction l with
  | id => intros; rfl
  | trans _ _ ih jk => intro c t; exact (ih t).trans (jk t)
  | symm _ ih => intro c t; exact (ih t).symm
  | assoc => intros; rfl
  | left _ r ih => intro c t; exact ih (push r t)
  | right l _ ih => intro c t; exact congrArg (push l) (ih t)
  | unitL => intros; rfl
  | unitR => intros; rfl

theorem routes_iff {w : Expr K a b} : Nonempty (Route x w) ↔ word x = word w :=
  ⟨fun ⟨l⟩ => route_push l .unit, fun e => ⟨fromWord e⟩⟩

end NaturalCoherence.AppendixA.Labelled
