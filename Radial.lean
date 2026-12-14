module

public import NaturalCoherence.SphereQuotient

@[expose] public section

open Convexity
namespace NaturalCoherence.SphereQuotient
open SingularRelHomotopy
noncomputable section
variable {n : ℕ}
abbrev Shell (n : ℕ) := ↥(boundarySet (n+2))
def drop (v : E (n+1)) : E n := WithLp.toLp 2 fun i => v i.succ

lemma recover {a b : E (n+1)} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (e : drop a = drop b) : a = b := by
  have h : ∀ i : Fin (n+2), a i.succ = b i.succ := fun i => congrArg (· i) e
  rw [Fin.sum_univ_succ] at ha hb
  simp_rw [h] at ha
  ext i
  exact Fin.cases (add_right_cancel (ha.trans hb.symm)) h i

lemma nz (x : Shell n) : drop (vec x.val) ≠ 0 := by
  intro h
  have e := recover (sum_vec x.val) (b := 0) (by simp) (by rw [h]; rfl)
  have g := (vec_eq_zero_iff x.val).mp e
  rw [(gauge_eq_one_iff x.val).mpr x.property] at g
  exact one_ne_zero g

def radial (x : Shell n) : Sph n :=
  ⟨‖drop (vec x.val)‖⁻¹ • drop (vec x.val), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]⟩

lemma inj : Function.Injective (radial (n := n)) := by
  intro x y e
  let a := drop (vec x.val)
  let b := drop (vec y.val)
  have h : ‖a‖⁻¹ • a = ‖b‖⁻¹ • b := congrArg Subtype.val e
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (nz x)
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr (nz y)
  let t := ‖a‖ * ‖b‖⁻¹
  have ht : 0 < t := mul_pos ha (inv_pos.mpr hb)
  have he : vec x.val = t • vec y.val := by
    apply recover (sum_vec _) (by change ∑ i, t * vec y.val i = 0; rw [← Finset.mul_sum, sum_vec, mul_zero])
    change a = t • b
    unfold t; rw [mul_smul, ← h, smul_inv_smul₀ ha.ne']
  obtain ⟨i,hi⟩ := exists_argmin (vec y.val)
  have hx := gauge_eq_of_vec_eq_smul _ _ t ht.le he i hi
  have hy := gauge_eq_vec _ i hi
  rw [(gauge_eq_one_iff _).mpr x.property] at hx
  rw [(gauge_eq_one_iff _).mpr y.property] at hy
  have ht1 : t = 1 := by linear_combination -hx + t * hy
  rw [ht1,one_smul] at he
  exact Subtype.ext (ext_of_vec he)

lemma onto : Function.Surjective (radial (n := n)) := by
  intro y
  let w : E (n+1) := WithLp.toLp 2 (Fin.cons (-(∑ i, y.val i)) (fun i => y.val i))
  have hw : drop w = y.val := by ext i; simp [drop,w]
  have hw0 : w ≠ 0 := by
    intro e
    have h := mem_sphere_zero_iff_norm.mp y.property
    rw [← hw,e, show drop (0 : E (n+1)) = 0 by ext; simp [drop],norm_zero] at h
    exact zero_ne_one h
  have hsum : ∑ i, w i = 0 := by rw [Fin.sum_univ_succ]; simp [w]
  obtain ⟨i₀, hi₀⟩ := exists_argmin w
  have hneg : w i₀ < 0 := by
    by_contra hc
    push Not at hc
    apply hw0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc.trans (hi₀ j))).1 hsum
    ext j
    simpa using hall j (Finset.mem_univ j)
  have hp : 0 < -(cc (n+1) * w i₀) := neg_pos.mpr (mul_neg_of_pos_of_neg cc_pos hneg)
  let t := (-(cc (n+1) * w i₀))⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have ht0 : t * w i₀ = -(cc (n+1))⁻¹ := by unfold t; field_simp [cc_ne, hneg.ne]
  let x : Simp (n+1) := ofFun (fun i => (cc (n+1))⁻¹ + t * w i)
    (fun i => by linarith [mul_le_mul_of_nonneg_left (hi₀ i) ht.le])
    (by rw [Finset.sum_add_distrib, sum_inv_cc, ← Finset.mul_sum, hsum, mul_zero, add_zero])
  have hx : vec x = t • w := by ext i; simp [x]
  have hx' : gauge x = 1 := by
    rw [gauge_eq_of_vec_eq_smul x w t ht.le hx i₀ hi₀, mul_assoc, ht0]
    field_simp [cc_ne]
  refine ⟨⟨x,(gauge_eq_one_iff _).mp hx'⟩,Subtype.ext ?_⟩
  change ‖drop (vec x)‖⁻¹ • drop (vec x) = y.val
  rw [hx, show drop (t • w) = t • drop w by rfl, hw,norm_smul,
    mem_sphere_zero_iff_norm.mp y.property,mul_one,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']

def radialHomeo (n : ℕ) : Shell n ≃ₜ Sph n := by
  haveI : CompactSpace (Shell n) := by
    apply isCompact_iff_compactSpace.mp
    exact (show IsClosed (boundarySet (n+2)) by
      simp only [boundarySet, Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const).isCompact
  have hc : Continuous (fun x : Shell n => drop (vec x.val)) := by
    have h := continuous_vec (n := n+1)
    unfold drop
    fun_prop
  have hh : Continuous (radial (n := n)) :=
    ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul hc).subtype_mk _
  exact hh.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj,onto⟩)
end
end NaturalCoherence.SphereQuotient
