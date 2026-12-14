module

public import NaturalCoherence.SingularRelHomotopyEq
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))
abbrev Q (n : ℕ) := Fin n → I
abbrev B (n : ℕ) := Cube.boundary (Fin n)
def stick (n : ℕ) : Q n → D n :=
  Nat.rec (motive := fun k => Q k → D k) (fun _ => StdSimplex.single 0)
    (fun _ prev t => prismPt (t 0) (prev (fun i => t i.succ))) n

lemma step {n : ℕ} (t : Q (n+1)) :
    stick (n+1) t = prismPt (t 0) (stick n (fun i => t i.succ)) := rfl

lemma contStick (n : ℕ) : Continuous (stick n) := by
  induction n with
  | zero => exact continuous_const (y := (StdSimplex.single 0 : D 0))
  | succ n ih =>
    exact continuous_prismPt.comp ((continuous_apply (0 : Fin (n+1))).prodMk
      (ih.comp (show Continuous fun t : Q (n+1) => fun i : Fin n => t i.succ from
        continuous_pi fun i => continuous_apply _)))

lemma surj (n : ℕ) : Function.Surjective (stick n) := by
  induction n with
  | zero =>
    intro z
    refine ⟨fun _ => 0, ?_⟩
    ext i
    have h := sum_weights z
    have e := sum_weights (stick 0 (fun _ => 0))
    fin_cases i
    simpa using e.trans h.symm
  | succ n ih =>
    intro z
    obtain ⟨⟨t,w⟩,rfl⟩ := prismPt_surjective z
    obtain ⟨x,rfl⟩ := ih w
    refine ⟨Fin.cons t x, ?_⟩
    simp [step]

lemma boundary (n : ℕ) (t : Q n) : stick n t ∈ boundarySet n ↔ t ∈ B n := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨i,h⟩
      fin_cases i
      have hz : (stick 0 t).weights 0 = 1 := by simp
      exact absurd (h.symm.trans hz) zero_ne_one
    · rintro ⟨i,_⟩; exact Fin.elim0 i
  | succ n ih =>
    let y : Q n := fun i => t i.succ
    constructor
    · rintro ⟨j,h⟩
      cases j using Fin.cases with
      | zero => exact ⟨0, Or.inl (Subtype.ext h)⟩
      | succ j =>
        change (1 - (t 0 : ℝ)) * (stick n y).weights j = 0 at h
        rcases mul_eq_zero.mp h with h|h
        · exact ⟨0, Or.inr (Subtype.ext (sub_eq_zero.mp h).symm)⟩
        · obtain ⟨k,hk⟩ := (ih y).mp ⟨j,h⟩
          exact ⟨k.succ,hk⟩
    · rintro ⟨i,h⟩
      cases i using Fin.cases with
      | zero =>
        rcases h with h|h
        · exact ⟨0,congrArg Subtype.val h⟩
        · exact ⟨(0 : Fin (n+1)).succ, by rw [step,prismPt_weights_succ,h]; simp⟩
      | succ i =>
        obtain ⟨k,hk⟩ := (ih y).mpr ⟨i,h⟩
        exact ⟨k.succ,mul_eq_zero_of_right _ hk⟩

lemma fibres (n : ℕ) (t s : Q n) (h : stick n t = stick n s) :
    t = s ∨ t ∈ B n := by
  induction n with
  | zero => exact Or.inl (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨a,b⟩ := prismPt_injective h
    rcases b with b|b
    · exact Or.inr ⟨0,Or.inr b⟩
    rcases ih _ _ b with c|⟨j,hj⟩
    · left; funext i; cases i using Fin.cases with
      | zero => exact a
      | succ i => exact congrFun c i
    · exact Or.inr ⟨j.succ,hj⟩

lemma quot (n : ℕ) : Topology.IsQuotientMap (stick n) :=
  .of_surjective_continuous (surj n) (contStick n)
end
end NaturalCoherence.Stick
