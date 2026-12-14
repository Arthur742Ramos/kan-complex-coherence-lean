module

public import PrivateBase

@[expose] public section

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open NaturalCoherence NaturalCoherence.Lambda NaturalCoherence.LambdaKan
namespace ACPrivate
noncomputable section

open EqualDuration.Unital ReductionLoops
variable (K : NKan) (x : K.Obj)
lemma degen (n i : ℕ) (hi : i ≤ n) :
    K.degen n i (constant K x n) = constant K x (n+1) := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ n h =>
    cases i with
    | zero => rfl
    | succ i =>
      have e := Nat.le_of_succ_le_succ hi
      exact (K.degen_degen n (constant K x n) (Nat.zero_le i) e).trans
        (congrArg (K.degen (n+1) 0) (h i e))

def squash : NKan.Hom (normalized K) (normalized K) where
  map n _ := constant K x n
  map_face n i _ h := (face K x n i h).symm
  map_degen n i _ h := (degen K x n i h).symm
  map_fill L := (normalize_all K _ x (fun _ _ _ => rfl)).symm

theorem structural {a b : (normalized K).Obj} {T U : Expr (normalized K) a b} (D : Decorated T U) :
    (selectedDecorated ((squash K x).mapDecorated D)).simplex = constant K x 2 :=
  (squash K x).selectedDecorated_map D
theorem iter_eq (n : ℕ) : iter (normalized K) x n = (normalized K).reflPath x := by
  have h := strict (normalized K) x (squash K x) n
  exact h.symm.trans (NKan.pathSpace_ext rfl)
theorem null_eq (n : ℕ) : (ReductionLoops.null (normalized K) x n).simplex = constant K x 2 := by
  let F := squash K x
  let Y := normalized K
  induction n with
  | zero => exact F.reflPath2_map (Y.reflPath x) (Y.reflPath x) rfl
  | succ n h =>
    let p := iter Y x n
    have hp : p.simplex = F.map 1 p.simplex := congrArg (fun z => z.simplex) (iter_eq K x n)
    exact F.transPath2_map (Y.leftUnitorPath2 p) (ReductionLoops.null Y x n)
      (Y.leftUnitorPath2 p) (ReductionLoops.null Y x n) rfl (F.leftUnitorPath2_map p p rfl hp) h
theorem compare_eq (m n : ℕ) :
    (ReductionLoops.compare (normalized K) x m n).simplex = constant K x 2 := by
  let F := squash K x
  let Y := normalized K
  let p := iter Y x n
  have hp : p.simplex = F.map 1 p.simplex := congrArg (fun z => z.simplex) (iter_eq K x n)
  let r := ReductionLoops.null Y x m
  let s := ReductionLoops.null Y x n
  exact F.transPath2_map r (Y.symmPath2 s) r (Y.symmPath2 s) rfl (null_eq K x m)
    (F.symmPath2_map s s rfl hp (null_eq K x n))
end
end ACPrivate
