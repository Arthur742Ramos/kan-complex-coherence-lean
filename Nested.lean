module

public import Constant

@[expose] public section

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open NaturalCoherence NaturalCoherence.Lambda NaturalCoherence.LambdaKan
namespace ACPrivate
noncomputable section

open HigherTerms ReductionLoops Term
namespace Nested

def first (t : Term) := (outer t).concat (finish t)
def second (t : Term) := (inner t).concat (finish t)
theorem source (t : Term) : cls (app I (app I t)) = cls t :=
  cls_eq_iff.mpr (first t).toBetaEtaConv
theorem counts (t : Term) : (first t).length = 2 ∧ (second t).length = 2 := ⟨rfl,rfl⟩

def retarget {Y : NKan} {a : Y.Obj} {p q r : Y.PathSpace a a}
    (h : p = r) (k : q = r) (η : Y.Path2 p q) : Y.Path2 r r := by subst p q; exact η
lemma retained {Y : NKan} {a : Y.Obj} {p q r : Y.PathSpace a a}
    (h : p = r) (k : q = r) (η : Y.Path2 p q) :
    (retarget h k η).simplex = η.simplex := by subst p q; rfl

variable (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d)
abbrev fibre (t : Term) := KA2c (A (cls t)) (c (cls t))
abbrev baseEdge (t : Term) := (fibre A c t).reflPath default
abbrev total := TKan A c
abbrev Y := normalized (total A c)
abbrev x (t : Term) := vertex A c (cls t)
abbrev loop (t : Term) := (Y A c).reflPath (x A c t)

def chosen (t : Term) : Cell A c (cls t) (baseEdge A c t) :=
  retarget (iter_eq (total A c) (x A c t) (first t).length)
    (iter_eq (total A c) (x A c t) (second t).length)
    (ReductionLoops.compare (Y A c) (x A c t) (first t).length (second t).length)
theorem degenerate (t : Term) :
    chosen A c t = (Y A c).reflPath2 (loop A c t) := by
  apply NKan.path2_ext (K := Y A c)
  unfold chosen
  erw [retained,compare_eq]
  exact (degen (total A c) (x A c t) 1 1 (by decide)).symm

theorem zero (t : Term) : coord A c (cls t) (baseEdge A c t) (chosen A c t) = 0 := by
  erw [degenerate]
  exact zero_coord A c (cls t) (baseEdge A c t)

abbrev Classes (t : Term) :=
  Quot (fun w z : Cell A c (cls t) (baseEdge A c t) => Nonempty ((Y A c).Path3 w z))
def classes (t : Term) : Classes A c t ≃ A (cls t) :=
  allClasses A c (cls t) (baseEdge A c t)
def integer : Classes IK.A IK.c0 I ≃ ℤ := (classes IK.A IK.c0 I).trans IK.eI.toEquiv
theorem trivial : Subsingleton (Classes IK.A IK.c0 Term.K) :=
  (classes IK.A IK.c0 Term.K).subsingleton_congr.mpr inferInstance
theorem integer_add (p q : Cell IK.A IK.c0 (cls I) (baseEdge IK.A IK.c0 I)) :
    integer (Quot.mk _ ((Y IK.A IK.c0).transPath2 p q)) =
      integer (Quot.mk _ p) + integer (Quot.mk _ q) :=
  (congrArg IK.eI (add_coord IK.A IK.c0 (cls I) (baseEdge IK.A IK.c0 I) p q)).trans
    (IK.eI.map_add _ _)
end Nested
end
end ACPrivate
