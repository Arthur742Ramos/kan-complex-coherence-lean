module

public import Cocycle

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.TripleGauge
open FillerTrees
noncomputable section
variable {K L : Obj}

open Simplicial EqualDuration.Unital
variable {A : SSet.{0}} {u v : A _⦋0⦌}

inductive Word (A : SSet.{0}) : A _⦋0⦌ → A _⦋0⦌ → Type where
  | nilLoop {a : A _⦋0⦌} : Word A a a
  /-- One occurrence of a specified edge of the input. -/
  | atomEdge {a b : A _⦋0⦌} : A.Edge a b → Word A a b
  /-- Binary bracketing at a common vertex. -/
  | concatEdge {a b c : A _⦋0⦌} : Word A a b → Word A b c → Word A a c

def readEdge (K : Obj) (x : A ⟶ K.X) (p : A.Edge u v) :
    (B K).PathSpace (x.app _ u) (x.app _ v) where
  simplex := (p.map x).edge
  source := ((one K 0).nface_eq (n := 0) (i := 1) (by decide) _).trans (p.map x).src_eq
  target := ((one K 0).nface_eq (n := 0) (i := 0) (by decide) _).trans (p.map x).tgt_eq

def read (K : Obj) (x : A ⟶ K.X) {u v : A _⦋0⦌} (t : Word A u v) :
    Expr (B K) (x.app _ u) (x.app _ v) := by
  induction t with
  | nilLoop => exact .unit
  | atomEdge p => exact .leaf (readEdge K x p)
  | concatEdge l r h k => exact .node h k

def shape (K : Obj) (x : A ⟶ K.X) (t : Word A u v) := Gauge.tree (read K x t)
lemma move_shape (f : K ⟶ L) (x : A ⟶ K.X) (t : Word A u v) :
    move f (shape K x t) = shape L (x ≫ f.hom) t := by
  induction t with
  | nilLoop => exact congrArg FillerTrees.Tree.leaf ((base f).path_refl _)
  | atomEdge => rfl
  | concatEdge l r h k => exact congrArg₂ FillerTrees.Tree.node h k

def castTree {a b : (B K).Obj} {t s : Tree (B K) a b} (h : t = s) (w : Shell t) : Shell s :=
  h ▸ w
lemma castTree_eq {a b : (B K).Obj} {t s : Tree (B K) a b} (h : t = s) (w : Shell t) :
    (castTree h w).simplex = w.simplex := by subst s; rfl
def pushed (f : K ⟶ L) (x : A ⟶ K.X) (t : Word A u v) (w : Shell (shape K x t)) :
    Shell (shape L (x ≫ f.hom) t) :=
  castTree (move_shape f x t) (push f _ w)
lemma pushed_eq (f : K ⟶ L) (x : A ⟶ K.X) (t : Word A u v) (w : Shell (shape K x t)) :
    (pushed f x t w).simplex = (base f).map 3 w.simplex := by
  exact castTree_eq _ (push f _ w)
def castShell (t : Word A u v) {x y : A ⟶ K.X} (h : x = y) (w : Shell (shape K x t)) :
    Shell (shape K y t) := h ▸ w
lemma castShell_eq (t : Word A u v) {x y : A ⟶ K.X} (h : x = y) (w : Shell (shape K x t)) :
    (castShell t h w).simplex = w.simplex := by subst y; rfl
def wordWitness (t : Word A u v) (K : Obj) (x : A ⟶ K.X) : Shell (shape K x t) :=
  castShell t (Triple.unit_lift K x)
    (pushed (Triple.lift K x) (Triple.unit A) t (initial _))
theorem word_natural (t : Word A u v) (f : K ⟶ L) (x : A ⟶ K.X) :
    (base f).map 3 (wordWitness t K x).simplex = (wordWitness t L (x ≫ f.hom)).simplex := by
  unfold wordWitness
  erw [castShell_eq,castShell_eq,pushed_eq,pushed_eq]
  exact strict_cocycle f (shape (Triple.free A) (Triple.unit A) t) x
end
end NaturalCoherence.TripleGauge
