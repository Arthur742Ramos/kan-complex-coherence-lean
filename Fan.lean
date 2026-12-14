module

public import Descent

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

def fan (n : ℕ) : Q (n+1) → D 2 → D (n+2) :=
  Nat.rec (motive := fun k => Q (k+1) → D 2 → D (k+2))
    (fun _ z => z) (fun _ f t z => prismPt (t 0) (f (fun i => t i.succ) z)) n

lemma fanStep (t : Q (n+2)) (z : D 2) :
    fan (n+1) t z = prismPt (t 0) (fan n (fun j => t j.succ) z) := rfl

lemma contFan (n : ℕ) : Continuous fun p : Q (n+1) × D 2 => fan n p.1 p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    apply continuous_prismPt.comp (f := fun z : Q (n+2) × D 2 =>
      (z.1 0, fan n (fun i => z.1 i.succ) z.2))
    refine Continuous.prodMk (by fun_prop) ?_
    exact ih.comp (show Continuous (fun z : Q (n+2) × D 2 => ((fun i : Fin (n+1) => z.1 i.succ),z.2)) from by fun_prop)

lemma fanBoundary (t : Q (n+1)) (h : t ∈ B (n+1)) :
    (t (Fin.last n) = 0 ∨ t (Fin.last n) = 1) ∨
    (∀ a b, fan n t a = fan n t b) ∨
    ∃ i : Fin (n+3), i.val < n ∧ ∀ a, (fan n t a).weights i = 0 := by
  induction n with
  | zero =>
    obtain ⟨i,h⟩ := h
    exact Or.inl ((show i = Fin.last 0 by omega) ▸ h)
  | succ n ih =>
    obtain ⟨i,hi⟩ := h
    cases i using Fin.cases with
    | zero =>
      rcases hi with e|e
      · exact Or.inr (Or.inr ⟨0,Nat.succ_pos _,fun _ => congrArg Subtype.val e⟩)
      · exact Or.inr (Or.inl (fun a b => by rw [fanStep,fanStep,e,prismPt_one,prismPt_one]))
    | succ i =>
      rcases ih (fun j => t j.succ) ⟨i,hi⟩ with e|e|⟨k,hk,e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl (fun a b => by rw [fanStep,fanStep,e a b]))
      · exact Or.inr (Or.inr ⟨k.succ,Nat.succ_lt_succ hk,
          fun a => mul_eq_zero_of_right _ (e a)⟩)

def face (i : Fin (n+2)) (z : D n) : D (n+1) := StdSimplex.map i.succAbove z

lemma faceStep (t : I) (z : D n) (i : Fin (n+2)) :
    face i.succ (prismPt t z) = prismPt t (face i z) := by
  ext k
  unfold face
  rcases Fin.eq_self_or_eq_succAbove i.succ k with rfl|⟨j,rfl⟩
  · rw [map_weights_self,prismPt_weights_succ,map_weights_self,mul_zero]
  rw [map_weights_succAbove]
  cases j using Fin.cases with
  | zero => rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]; rfl
  | succ j => rw [Fin.succ_succAbove_succ,prismPt_weights_succ,prismPt_weights_succ,
      map_weights_succAbove]

def ix (n : ℕ) (j : Fin 3) : Fin (n+3) := ⟨n+j.val,by omega⟩
def line (s : I) := stick 1 (fun _ => s)
def edge (j : Fin 3) (s : I) := face j (line s)

lemma fanFace (j : Fin 3) (t : Q (n+1)) (s : I) :
    fan n t (edge j s) = face (ix n j) (stick (n+1) (Function.update t (Fin.last n) s)) := by
  induction n with
  | zero =>
    have e : Function.update t (Fin.last 0) s = fun _ => s := by
      funext i
      rw [(show i = Fin.last 0 by omega),Function.update_self]
    rw [e]
    have hj : ix 0 j = j := Fin.ext (Nat.zero_add _)
    rw [hj]
    rfl
  | succ n ih =>
    have e : ix (n+1) j = (ix n j).succ := Fin.ext (by simp [ix]; omega)
    have e' : (fun i : Fin (n+1) => Function.update t (Fin.last (n+1)) s i.succ) =
        Function.update (fun i => t i.succ) (Fin.last n) s := by
      funext i
      rw [show Fin.last (n+1) = (Fin.last n).succ from rfl]
      simp [Function.update_apply]
    rw [e,step (Function.update t _ _),e',Function.update_of_ne (by simp),faceStep,fanStep,ih]
end
end NaturalCoherence.Stick
