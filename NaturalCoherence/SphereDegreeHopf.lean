module

public import NaturalCoherence.SphereDegree
public import NaturalCoherence.BasedSphereExamples

@[expose] public section


/-!
# The homological degree on `S²` is the Hopf coordinate

`SphereDegree.lean` defines the homological degree `sphereDeg k` on `π_{k+2}(K(S^{k+2}))` (the
integer of the Hurewicz class under `H_{k+2}(K(S^{k+2}); ℤ) ≅ ℤ`). For `k = 0` the repository also
has the Hopf coordinate `degK : HomotopyClasses K(S²) 2 ≃ ℤ` (sections 40-42, winding numbers of
lifts through the Hopf fibration). This file proves that they are the same function.

* `hurewicz_alternating`: **chain-level boundary relation**, for every simplicial set, every
  dimension and all coefficients: if the faces of `τ : Δ[n+2] ⟶ X` are pointed simplices
  `f 0, …, f (n+2)`, then `∑ (-1)^i • hurewicz R (f i) = 0`. `hurewicz_alternating₃` is the case of
  a `3`-simplex, and `hurewicz_mulStruct` the additivity along a Mathlib `MulStruct`.
* `sphereDeg_alternating`, `sphereDeg_mulStruct`: the same for `sphereDeg k`.
* `degK_alternating`, `degK_mulStruct`: the same for the Hopf coordinate (from
  `SphereUnitors.class_alternating`).
* **`sphereDeg_eq_degK`**: `sphereDeg 0 c = degK c` for every class `c`.
* `sphereDeg_unitors`: the chosen unitors of `K(S²)` have homological degree `-1`, the identity
  `2`-cell `0`.
* `sphereDegEquiv`, `sphereDeg_bijective`: the homological degree is a bijection
  `π₂(K(S²)) ≃ ℤ`; `hurewiczClass_injective`: the Hurewicz map of `K(S²)` in degree `2` is
  injective.
* `singDeg_eq_pi2EquivS`: on `Sing S²`, the integer of the Hurewicz class under
  `singHomologyIso 0 : H₂(Sing S²; ℤ) ≅ ℤ` is `pi2EquivS`.

`HomotopyClasses` carries no group structure in this repository, so the statements are about
functions to `ℤ`, together with additivity along `MulStruct`.
-/

open CategoryTheory Limits Simplicial HomologicalComplex

universe w v u

namespace NaturalCoherence.SphereModel

open SSet

/-! ## The chain-level alternating relation -/

section Chain

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
variable {X : SSet.{w}} {x : X _⦋0⦌}

/-- The boundary of `ι τ - ι const`, for an `(n+2)`-simplex `τ` with pointed faces `f i`, is the
alternating sum of the Hurewicz chains of the faces. -/
lemma faceChain_d {n : ℕ} (τ : Δ[n + 2] ⟶ X) (f : Fin (n + 3) → X.PtSimplex (n + 1) x)
    (hf : ∀ i, stdSimplex.δ i ≫ τ = (f i).map) :
    (X.ιChainComplex (yonedaEquiv τ) - X.ιChainComplex (cst (n + 2) x)) ≫
        (X.chainComplex R).d (n + 2) (n + 1) =
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • ptChain R (f i) := by
  rw [Preadditive.sub_comp, ιChainComplex_d, ιChainComplex_d, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← smul_sub, ptChain, simplexOf, ← hf i, stdSimplex.yonedaEquiv_δ_comp, δ_cst]

variable [CategoryWithHomology C]

/-- **The alternating relation for Hurewicz classes.** If the faces of an `(n+2)`-simplex `τ` of
a simplicial set `X` are the pointed simplices `f 0, …, f (n+2)`, then
`∑ (-1)^i • hurewicz R (f i) = 0` in `H_{n+1}(X; R)`. No Kan condition. -/
theorem hurewicz_alternating {n : ℕ} (τ : Δ[n + 2] ⟶ X)
    (f : Fin (n + 3) → X.PtSimplex (n + 1) x) (hf : ∀ i, stdSimplex.δ i ≫ τ = (f i).map) :
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • hurewicz R (f i) = 0 := by
  have hd := faceChain_d R τ f hf
  have key : ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      (X.chainComplex R).liftCycles (ptChain R (f i)) n (by simp) (ptChain_d R (f i)) =
      (X.chainComplex R).liftCycles
        (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • ptChain R (f i)) n (by simp)
        (by rw [← hd, Category.assoc, d_comp_d, comp_zero]) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles (n + 1))]
    simp [Preadditive.sum_comp]
  simp only [hurewicz]
  simp_rw [← Preadditive.zsmul_comp]
  rw [← Preadditive.sum_comp, key]
  exact (X.chainComplex R).liftCycles_homologyπ_eq_zero_of_boundary _ n (by simp) _ hd.symm

/-- The alternating relation for a `3`-simplex with pointed faces. -/
theorem hurewicz_alternating₃ (τ : Δ[3] ⟶ X) (f₀ f₁ f₂ f₃ : X.PtSimplex 2 x)
    (h₀ : stdSimplex.δ 0 ≫ τ = f₀.map) (h₁ : stdSimplex.δ 1 ≫ τ = f₁.map)
    (h₂ : stdSimplex.δ 2 ≫ τ = f₂.map) (h₃ : stdSimplex.δ 3 ≫ τ = f₃.map) :
    hurewicz R f₀ - hurewicz R f₁ + hurewicz R f₂ - hurewicz R f₃ = 0 := by
  have h := hurewicz_alternating R τ ![f₀, f₁, f₂, f₃] (fun i => by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃)
  rw [Fin.sum_univ_four] at h
  change (-1 : ℤ) ^ (0 : ℕ) • hurewicz R f₀ + (-1 : ℤ) ^ (1 : ℕ) • hurewicz R f₁ +
    (-1 : ℤ) ^ (2 : ℕ) • hurewicz R f₂ + (-1 : ℤ) ^ (3 : ℕ) • hurewicz R f₃ = 0 at h
  have e2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have e3 : (-1 : ℤ) ^ 3 = -1 := by norm_num
  rw [pow_zero, pow_one, e2, e3, one_smul, one_smul, neg_smul, one_smul] at h
  rw [← h]
  abel

/-- **Hurewicz classes are additive along `MulStruct`**, in dimension `2`. -/
theorem hurewicz_mulStruct {f g fg : X.PtSimplex 2 x} (m : PtSimplex.MulStruct f g fg 0) :
    hurewicz R fg = hurewicz R f + hurewicz R g := by
  have h := hurewicz_alternating₃ R m.map g fg f .const m.δ_castSucc_castSucc_map
    m.δ_succ_castSucc_map m.δ_succ_succ_map
    (m.δ_map_of_gt 3 (by rw [Fin.lt_def]; decide))
  rw [hurewicz_const, sub_zero] at h
  refine (sub_eq_zero.1 ?_).symm
  rw [← h]
  abel

end Chain

/-! ## The homological degree -/

section Degree

open BasedSphereExamples ActualSpheres Based Geometric SphereUnitors SphereTwoPi

/-- `endInt` as an additive map. -/
def endIntHom : (Zc ⟶ Zc) →+ ℤ where
  toFun := endInt
  map_zero' := rfl
  map_add' _ _ := rfl

lemma endIntHom_apply (φ : Zc ⟶ Zc) : endIntHom φ = endInt φ := rfl

/-- **The alternating relation for the homological degree**, in every dimension. -/
theorem sphereDeg_alternating (k : ℕ) (τ : Δ[k + 3] ⟶ KSph k)
    (f : Fin (k + 4) → (KSph k).PtSimplex (k + 2) (aKSph k))
    (hf : ∀ i, stdSimplex.δ i ≫ τ = (f i).map) :
    ∑ i : Fin (k + 4), (-1 : ℤ) ^ (i : ℕ) * sphereDeg k (HomotopyClasses.mk (f i)) = 0 := by
  have h := congrArg (fun φ => endIntHom (φ ≫ (sphereHomologyIso k Zc).hom))
    (hurewicz_alternating Zc τ f hf)
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, map_sum, map_zsmul, zero_comp,
    map_zero, smul_eq_mul] at h
  exact h

/-- The alternating relation for the homological degree on `K(S²)`. -/
theorem sphereDeg_alternating₃ (τ : Δ[3] ⟶ KS) (f₀ f₁ f₂ f₃ : KS.PtSimplex 2 aK)
    (h₀ : stdSimplex.δ 0 ≫ τ = f₀.map) (h₁ : stdSimplex.δ 1 ≫ τ = f₁.map)
    (h₂ : stdSimplex.δ 2 ≫ τ = f₂.map) (h₃ : stdSimplex.δ 3 ≫ τ = f₃.map) :
    sphereDeg 0 (HomotopyClasses.mk f₀) - sphereDeg 0 (HomotopyClasses.mk f₁) +
      sphereDeg 0 (HomotopyClasses.mk f₂) - sphereDeg 0 (HomotopyClasses.mk f₃) = 0 := by
  have h := congrArg (fun φ => endIntHom (φ ≫ (sphereHomologyIso 0 Zc).hom))
    (hurewicz_alternating₃ Zc τ f₀ f₁ f₂ f₃ h₀ h₁ h₂ h₃)
  simp only [Preadditive.sub_comp, Preadditive.add_comp, map_sub, map_add, zero_comp,
    map_zero] at h
  exact h

lemma degK_mk (f : KS.PtSimplex 2 aK) :
    degK (HomotopyClasses.mk f) = pi2EquivS (HomotopyClasses.mk (pushB f)) := rfl

/-- The alternating relation for the Hopf coordinate on `K(S²)`. -/
theorem degK_alternating (τ : Δ[3] ⟶ KS) (f : Fin 4 → KS.PtSimplex 2 aK)
    (hf : ∀ i, stdSimplex.δ i ≫ τ = (f i).map) :
    degK (HomotopyClasses.mk (f 0)) - degK (HomotopyClasses.mk (f 1)) +
      degK (HomotopyClasses.mk (f 2)) - degK (HomotopyClasses.mk (f 3)) = 0 := by
  have h := class_alternating (yonedaEquiv (τ ≫ BasedSphereExamples.ι)) (fun i => pushB (f i))
    (fun i => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply, ← Category.assoc, hf i]
      rfl)
  simp only [degK_mk]
  exact h

/-- The alternating relation for the Hopf coordinate, with the four faces named. -/
theorem degK_alternating₃ (τ : Δ[3] ⟶ KS) (f₀ f₁ f₂ f₃ : KS.PtSimplex 2 aK)
    (h₀ : stdSimplex.δ 0 ≫ τ = f₀.map) (h₁ : stdSimplex.δ 1 ≫ τ = f₁.map)
    (h₂ : stdSimplex.δ 2 ≫ τ = f₂.map) (h₃ : stdSimplex.δ 3 ≫ τ = f₃.map) :
    degK (HomotopyClasses.mk f₀) - degK (HomotopyClasses.mk f₁) +
      degK (HomotopyClasses.mk f₂) - degK (HomotopyClasses.mk f₃) = 0 :=
  degK_alternating τ ![f₀, f₁, f₂, f₃] (fun i => by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃)

/-- The homological degree is additive along `MulStruct`. -/
theorem sphereDeg_mulStruct {f g fg : KS.PtSimplex 2 aK} (m : PtSimplex.MulStruct f g fg 0) :
    sphereDeg 0 (HomotopyClasses.mk fg) =
      sphereDeg 0 (HomotopyClasses.mk f) + sphereDeg 0 (HomotopyClasses.mk g) := by
  have h := sphereDeg_alternating₃ m.map g fg f .const m.δ_castSucc_castSucc_map
    m.δ_succ_castSucc_map m.δ_succ_succ_map
    (m.δ_map_of_gt 3 (by rw [Fin.lt_def]; decide))
  have h0 : sphereDeg 0 (HomotopyClasses.mk (RelativeMorphism.const : KS.PtSimplex 2 aK)) = 0 :=
    sphereDeg_one 0
  rw [h0] at h
  omega

/-- The Hopf coordinate is additive along `MulStruct`. -/
theorem degK_mulStruct {f g fg : KS.PtSimplex 2 aK} (m : PtSimplex.MulStruct f g fg 0) :
    degK (HomotopyClasses.mk fg) = degK (HomotopyClasses.mk f) + degK (HomotopyClasses.mk g) := by
  have h := degK_alternating₃ m.map g fg f .const m.δ_castSucc_castSucc_map
    m.δ_succ_castSucc_map m.δ_succ_succ_map
    (m.δ_map_of_gt 3 (by rw [Fin.lt_def]; decide))
  have h0 : degK (HomotopyClasses.mk (RelativeMorphism.const : KS.PtSimplex 2 aK)) = 0 :=
    degK_const_sigma.1
  rw [h0] at h
  omega

/-- Every integer is simultaneously the homological degree and the Hopf coordinate of a pointed
triangle of `K(S²)`. -/
theorem exists_ptSimplex_deg (n : ℤ) :
    ∃ s : KS.PtSimplex 2 aK,
      sphereDeg 0 (HomotopyClasses.mk s) = n ∧ degK (HomotopyClasses.mk s) = n := by
  have hσ₁ : sphereDeg 0 (HomotopyClasses.mk (pullPt (sigma 1) : KS.PtSimplex 2 aK)) = 1 :=
    sphereDeg_sigma 0
  have hσ₂ := degK_const_sigma.2
  have hc₁ : sphereDeg 0 (HomotopyClasses.mk (RelativeMorphism.const : KS.PtSimplex 2 aK)) = 0 :=
    sphereDeg_one 0
  have hc₂ : degK (HomotopyClasses.mk (RelativeMorphism.const : KS.PtSimplex 2 aK)) = 0 :=
    degK_const_sigma.1
  induction n using Int.induction_on with
  | zero => exact ⟨.const, hc₁, hc₂⟩
  | succ n ih =>
    obtain ⟨s, h₁, h₂⟩ := ih
    obtain ⟨r, ⟨m⟩⟩ := PtSimplex.MulStruct.nonempty s (pullPt (sigma 1) : KS.PtSimplex 2 aK) 0
    exact ⟨r, by rw [sphereDeg_mulStruct m, h₁, hσ₁], by rw [degK_mulStruct m, h₂, hσ₂]⟩
  | pred n ih =>
    obtain ⟨s, h₁, h₂⟩ := ih
    obtain ⟨q, ⟨mq⟩⟩ :=
      PtSimplex.MulStruct.exists_left_inverse (pullPt (sigma 1) : KS.PtSimplex 2 aK) 0
    have q₁ := sphereDeg_mulStruct mq
    have q₂ := degK_mulStruct mq
    rw [hc₁, hσ₁] at q₁
    rw [hc₂, hσ₂] at q₂
    obtain ⟨r, ⟨m⟩⟩ := PtSimplex.MulStruct.nonempty s q 0
    exact ⟨r, by rw [sphereDeg_mulStruct m, h₁]; omega, by rw [degK_mulStruct m, h₂]; omega⟩

/-- **The homological degree on `π₂(K(S²))` is the Hopf coordinate.** For every homotopy class
`c` of pointed triangles of `K(S²)`, the integer of its Hurewicz class under
`H₂(K(S²); ℤ) ≅ ℤ` equals the normalised Hopf degree `degK c`. -/
theorem sphereDeg_eq_degK (c : HomotopyClasses KS 2 aK) : sphereDeg 0 c = degK c := by
  obtain ⟨s, h₁, h₂⟩ := exists_ptSimplex_deg (degK c)
  have hc : HomotopyClasses.mk s = c := degK.injective h₂
  rw [← hc, h₁, hc]

/-- The Hurewicz map `π₂(K(S²)) → H₂(K(S²); ℤ) ≅ ℤ` is the Hopf coordinate. -/
theorem hurewiczClass_eq_degK (c : HomotopyClasses KS 2 aK) :
    endInt (hurewiczClass Zc c ≫ (sphereHomologyIso 0 Zc).hom) = degK c :=
  sphereDeg_eq_degK c

/-- **The chosen unitors of `K(S²)` have homological degree `-1`, the identity `2`-cell `0`.** -/
theorem sphereDeg_unitors :
    sphereDeg 0 (HomotopyClasses.mk (cellPtK lamK)) = -1 ∧
      sphereDeg 0 (HomotopyClasses.mk (cellPtK rhoK)) = -1 ∧
        sphereDeg 0 (HomotopyClasses.mk (cellPtK idCellK)) = 0 :=
  ⟨(sphereDeg_eq_degK _).trans degK_unitors.1, (sphereDeg_eq_degK _).trans degK_unitors.2.1,
    (sphereDeg_eq_degK _).trans degK_unitors.2.2⟩

/-- **The homological degree is a bijection `π₂(K(S²)) ≃ ℤ`.** -/
noncomputable def sphereDegEquiv : HomotopyClasses KS 2 aK ≃ ℤ where
  toFun := sphereDeg 0
  invFun := degK.symm
  left_inv c := by rw [sphereDeg_eq_degK, Equiv.symm_apply_apply]
  right_inv n := by rw [sphereDeg_eq_degK, Equiv.apply_symm_apply]

@[simp] lemma sphereDegEquiv_apply (c : HomotopyClasses KS 2 aK) :
    sphereDegEquiv c = sphereDeg 0 c := rfl

theorem sphereDegEquiv_eq_degK : sphereDegEquiv = degK :=
  Equiv.ext sphereDeg_eq_degK

theorem sphereDeg_bijective :
    Function.Bijective (sphereDeg 0 : HomotopyClasses KS 2 aK → ℤ) :=
  sphereDegEquiv.bijective

/-- The Hurewicz map of `K(S²)` in degree `2` (integer coefficients) is injective on homotopy
classes. -/
theorem hurewiczClass_injective :
    Function.Injective (hurewiczClass Zc : HomotopyClasses KS 2 aK → (Zc ⟶ KS.homology Zc 2)) :=
  fun c c' h => sphereDeg_bijective.1 (by
    change endInt (hurewiczClass Zc c ≫ _) = endInt (hurewiczClass Zc c' ≫ _)
    rw [h])

/-! ### The same statement on `Sing S²` -/

/-- The two computations of `H₂` are compatible with the inclusion `K(S²) ⟶ Sing S²`. -/
theorem homologyMap_ι_singHomologyIso :
    SSet.homologyMap (KSphι 0) Zc 2 ≫ (singHomologyIso 0 Zc).hom =
      (sphereHomologyIso 0 Zc).hom := by
  have i₁ := isIso_homologyMap_qhat 0 Zc 2
  have i₂ := isIso_homologyMap_classify_sigma 0 Zc 2
  have hc : SSet.homologyMap (qhat 0) Zc 2 ≫ SSet.homologyMap (KSphι 0) Zc 2 =
      SSet.homologyMap (classify (sigma 1)) Zc 2 := by
    rw [← SSet.homologyMap_comp]
    exact congrArg (fun g => SSet.homologyMap g Zc 2) (qhat_ι 0)
  simp only [singHomologyIso, sphereHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  rw [← cancel_epi (SSet.homologyMap (qhat 0) Zc 2), ← Category.assoc, hc,
    IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]

/-- **On `Sing S²`, the Hurewicz map `π₂ → H₂(Sing S²; ℤ) ≅ ℤ` is the normalised Hopf degree
`pi2EquivS`.** -/
theorem singDeg_eq_pi2EquivS (c : HomotopyClasses XS 2 SphereUnitors.a) :
    endInt (hurewiczClass Zc c ≫ (singHomologyIso 0 Zc).hom) = pi2EquivS c := by
  obtain ⟨g⟩ := c
  · change endInt (hurewicz Zc g ≫ _) = pi2EquivS (HomotopyClasses.mk g)
    have hn : hurewicz Zc (pullPt g) ≫ SSet.homologyMap (KSphι 0) Zc 2 = hurewicz Zc g :=
      hurewicz_naturality Zc _ (pullPt g) g (y := pt (T := SphT 1) (SphereQuotient.south 1)) rfl
        (congrArg RelativeMorphism.map (pushPt_pullPt g))
    have h := sphereDeg_eq_degK (HomotopyClasses.mk (pullPt g))
    have hd : degK (HomotopyClasses.mk (pullPt g)) = pi2EquivS (HomotopyClasses.mk g) :=
      congrArg pi2EquivS (homotopyClassesEquiv_mk_pullPt g)
    rw [hd] at h
    rw [← h]
    change _ = endInt (hurewicz Zc (pullPt g) ≫ _)
    rw [← hn, Category.assoc, homologyMap_ι_singHomologyIso]

end Degree

end NaturalCoherence.SphereModel
