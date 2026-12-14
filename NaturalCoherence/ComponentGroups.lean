module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Positive homotopy groups of a space with contractible components.
An explicit collar keeps the boundary fixed even if the contraction moves the base point. -/
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.ComponentGroups
noncomputable section
variable {N X : Type*} [Fintype N] [Nonempty N] [TopologicalSpace X] {x : X}

def clip (t : ℝ) : I := Set.projIcc (0 : ℝ) 1 zero_le_one t

def expand (s t : I) : I := clip ((1 + (s : ℝ)) * t - s / 2)
def height (t : I) : I := clip (min (4 * (t : ℝ)) (4 * (1 - (t : ℝ))))
def delayTime (s : I) (p : N → I) : I :=
  min s (Finset.univ.inf' Finset.univ_nonempty (fun i => height (p i)))

@[fun_prop] lemma clip_cont : Continuous clip := by unfold clip; fun_prop
lemma low {r : ℝ} (h : r ≤ 0) : clip r = 0 := Set.projIcc_of_le_left _ h
lemma high {r : ℝ} (h : 1 ≤ r) : clip r = 1 := Set.projIcc_of_right_le _ h

lemma expand_zero (t : I) : expand 0 t = t := by
  simp only [expand, show ((0 : I) : ℝ) = 0 by rfl, add_zero, one_mul, zero_div, sub_zero]
  exact Set.projIcc_of_mem _ t.property

lemma delay_boundary (s : I) {p : N → I} (h : p ∈ Cube.boundary N) :
    delayTime s p = 0 ∧ (fun i => expand s (p i)) ∈ Cube.boundary N := by
  obtain ⟨i, hi⟩ := h
  have a : height (p i) = 0 := by
    rcases hi with h|h <;> rw [h] <;> apply low <;> simp
  constructor
  · apply le_antisymm _ (show (0 : I) ≤ delayTime s p from (delayTime s p).property.1)
    exact (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ i)).trans a.le)
  · refine ⟨i, ?_⟩
    dsimp
    rcases hi with h|h
    · left; rw [h]; apply low; simp; linarith [s.property.1]
    · right; rw [h]; apply high; simp; linarith [s.property.1]

lemma delay_end (p : N → I) :
    delayTime 1 p = 1 ∨ (fun i => expand 1 (p i)) ∈ Cube.boundary N := by
  by_cases h : ∀ i, (1:ℝ)/4 ≤ p i ∧ (p i : ℝ) ≤ 3/4
  · left
    apply le_antisymm (min_le_left _ _)
    apply le_min le_rfl
    apply Finset.le_inf'
    intro i _
    exact (high (le_min (by linarith [(h i).1] : (1:ℝ) ≤ 4 * p i)
      (by linarith [(h i).2] : (1:ℝ) ≤ 4 * (1 - (p i : ℝ))))).ge
  · right
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨i, ?_⟩
    by_cases k : (1:ℝ)/4 ≤ p i
    · right; apply high; rw [show ((1 : I) : ℝ) = 1 by rfl]; linarith [hi k]
    · left; apply low; rw [show ((1 : I) : ℝ) = 1 by rfl]; linarith

omit [Fintype N] in
lemma in_component (f : Ω^ N X x) (p : N → I) : f p ∈ pathComponent x := by
  let i := Classical.arbitrary N
  have j : Joined (0 : N → I) p := ⟨{ toFun := fun s i => s * p i, continuous_toFun := by exact continuous_pi fun i => Continuous.subtype_mk (by change Continuous (fun s : I => (s : ℝ) * (p i : ℝ)); fun_prop) _, source' := by ext; simp, target' := by ext; simp }⟩
  have h := j.map f.val.continuous
  rw [f.property 0 ⟨i, Or.inl rfl⟩] at h
  exact h

def based (f : Ω^ N X x) : C(N → I, pathComponent x) :=
  ⟨fun p => ⟨f p, in_component f p⟩, f.val.continuous.subtype_mk _⟩

lemma based_boundary (f : Ω^ N X x) {p : N → I} (h : p ∈ Cube.boundary N) :
    based f p = ⟨x, Joined.refl x⟩ := Subtype.ext (f.property p h)

lemma rel (f g : Ω^ N X x) (hc : ContractibleSpace (pathComponent x)) :
    GenLoop.Homotopic f g := by
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic (pathComponent x)
  have h0 (y : pathComponent x) : H (0,y) = y := H.map_zero_left y
  have h1 (y : pathComponent x) : H (1,y) = a := H.map_one_left y
  let b : pathComponent x := ⟨x, Joined.refl x⟩
  let target : C(N → I, X) := ⟨fun p => (H (delayTime 1 p, b)).val, by
    unfold delayTime height
    fun_prop⟩
  have aux (l : Ω^ N X x) : l.val.HomotopicRel target (Cube.boundary N) := by
    refine ⟨{ toFun := fun t => (H (delayTime t.1 t.2,
                based l (fun i => expand t.1 (t.2 i)))).val
              continuous_toFun := by unfold delayTime height expand; fun_prop
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro p
      have h : delayTime 0 p = 0 := min_eq_left (show (0 : I) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i => height (p i)) from
          (Finset.univ.inf' Finset.univ_nonempty (fun i => height (p i))).property.1)
      simp only [h, expand_zero, h0]
      rfl
    · intro p
      change (H (delayTime 1 p, based l (fun i => expand 1 (p i)))).val =
        (H (delayTime 1 p, b)).val
      rcases delay_end p with h|h
      · rw [h, h1, h1]
      · rw [based_boundary l h]
    · intro s p hp
      change (H (delayTime s p, based l (fun i => expand s (p i)))).val = l.val p
      rw [(delay_boundary s hp).1, h0, based_boundary l (delay_boundary s hp).2,
        l.property p hp]
  exact (aux f).trans (aux g).symm

theorem trivial (N : Type*) [Fintype N] [Nonempty N] (hc : ContractibleSpace (pathComponent x)) :
    Subsingleton (HomotopyGroup N X x) := by
  constructor
  intro p q
  induction p using Quotient.inductionOn with | _ f =>
  induction q using Quotient.inductionOn with | _ g =>
  exact Quotient.sound (rel f g hc)

end
end NaturalCoherence.ComponentGroups
