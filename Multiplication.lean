module

public import Triangle
public import Comparison

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

open SplitClasses
variable {p q r : P x (n+1)}
abbrev Product (p q r : P x (n+1)) := PtSimplex.MulStruct p q r (Fin.last n)
lemma straightFace (m : Product p q r) (t : Q (n+1)) :
    cont m.map (fan n t (straight (t (Fin.last n)))) = loop r t := by
  change cont m.map (fan n t (edge 1 _)) = _
  rw [fanFace,Function.update_eq_self]
  exact cont_face _ m.δ_succ_castSucc_map _

lemma brokenFace (m : Product p q r) (t : Q (n+1)) :
    cont m.map (fan n t ((first.trans second) (t (Fin.last n)))) =
      GenLoop.transAt (Fin.last n) (loop q) (loop p) t := by
  rw [Path.trans_apply]
  let i := Fin.last n
  change _ = if (t i : ℝ) ≤ 1 / 2
      then loop q (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
      else loop p (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1)))
  split_ifs with h
  · rw [Set.projIcc_of_mem _ (show 2 * (t i : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by linarith [(t i).property.1],by change (t i : ℝ) ≤ _ at h; linarith⟩)]
    change cont m.map (fan n t (edge 0 _)) = _
    rw [fanFace]
    exact cont_face _ m.δ_castSucc_castSucc_map _
  · rw [Set.projIcc_of_mem _ (show 2 * (t i : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by change ¬ (t i : ℝ) ≤ _ at h; linarith,by linarith [(t i).property.2]⟩)]
    change cont m.map (fan n t (edge 2 _)) = _
    rw [fanFace]
    exact cont_face _ m.δ_succ_succ_map _

set_option maxHeartbeats 1200000 in
lemma fanHom (m : Product p q r) :
    GenLoop.Homotopic (loop r) (GenLoop.transAt (Fin.last n) (loop q) (loop p)) := by
  refine ⟨{ toFun := fun z => cont m.map (fan n z.2 (deform (z.1,z.2 (Fin.last n))))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact (cont m.map).continuous.comp ((contFan n).comp
      (continuous_snd.prodMk (deform.continuous.comp
        (continuous_fst.prodMk ((continuous_apply (Fin.last n)).comp continuous_snd)))))
  · intro t; simp only [deform.apply_zero]; exact straightFace m t
  · intro t; simp only [deform.apply_one]; exact brokenFace m t
  · intro s t ht
    change cont m.map (fan n t (deform (s,t _))) = loop r t
    rcases fanBoundary t ht with h|h|⟨j,hj,h⟩
    · rw [same s h];exact straightFace m t
    · rw [h _ (straight (t (Fin.last n)))];exact straightFace m t
    · obtain ⟨z,hz⟩ := exists_map_succAbove_of_weights_eq_zero _ j (h (deform (s,t (Fin.last n))))
      rw [← hz,cont_face j (m.δ_map_of_lt j hj),cont_const]
      exact ((loop r).property t ht).symm

theorem mul (m : Product p q r) :
    equiv x n (HomotopyClasses.mk r) =
      equiv x n (HomotopyClasses.mk p) * equiv x n (HomotopyClasses.mk q) := by
  exact (Quotient.sound (fanHom m)).trans (HomotopyGroup.mul_spec (i := Fin.last n)).symm
end
end NaturalCoherence.Stick
