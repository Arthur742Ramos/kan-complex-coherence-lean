module

public import NaturalCoherence.UnitHomology
public import NaturalCoherence.SphereModelRealization
public import NaturalCoherence.BasedSubcomplexHomology
public import NaturalCoherence.SphereModelAnodyne

@[expose] public section


/-!
# The numerical degree on the actual spheres: `H_{n+2}(q̂)` is an isomorphism

This closes the hypothesis left open by `SphereModel.degree_of_isIso` (section 47) and reduced in
section 50 (`isIso_q_iff`, `degree_of_homotopyEquiv`).

For `k : ℕ` let `S = S^{k+2}` (`SphT (k + 1)`), `σ = sigma (k + 1)` the quotient simplex
`Δ^{k+2} → S^{k+2}`, `K(S)` the based-vertex subcomplex of `Sing S` and
`q̂ = classify (pullPt σ) : Δ[k+2]/∂Δ[k+2] ⟶ K(S)` the classifying map of the quotient simplex.

* `isIso_homologyMap_classify_sigma`: `classify σ : Δ[k+2]/∂Δ[k+2] ⟶ Sing S^{k+2}` induces
  isomorphisms on simplicial homology in every degree. It is the adjoint of the homeomorphism
  `realizeSigma : |Δ[k+2]/∂Δ[k+2]| ≅ S^{k+2}` (`SphereModelRealization.lean`), and the realization
  unit of *any* simplicial set is a homology isomorphism (`UnitHomology.isIso_homologyMap_unit`).
* **`isIso_homologyMap_qhat`**: `H_d(q̂; R)` is an isomorphism for every `d`
  (`K(S) ⟶ Sing S` is a homotopy equivalence, `BasedSubcomplexHomology.lean`).
* `sphereHomologyIso : H_{k+2}(K(S^{k+2}); R) ≅ R` and `singHomologyIso :
  H_{k+2}(Sing S^{k+2}; R) ≅ R`, with generator the class of the quotient simplex.
* **`sphereDeg k : HomotopyClasses K(S^{k+2}) (k+2) → ℤ`**, the homological degree, with
  `sphereDeg_sigma = 1` and `sphereDeg_one = 0`. It is the integer of the Hurewicz class.
* **`isIso_homologyMap_classify_tetQ`** and **`degree_tet`**: the `S³` case in the notation of
  sections 43/47: `H₃(q̂; ℤ)` is an isomorphism, `deg [tetQ] = 1`, `deg [tetC] = 0`, with the
  formula of `degree_of_isIso`. No hypothesis remains.

Coefficients for the isomorphism statements: an abelian category with exact coproducts and exact
filtered colimits (as in `AnodyneHomology`); the degree uses `ℤ`.
-/

open CategoryTheory Limits Simplicial HomologicalComplex

universe u

namespace NaturalCoherence.SphereModel

open SSet BasedSphereExamples ActualSpheres Based Geometric UnitHomology BasedSingularHomology
open TopCat

section General

variable (k : ℕ)

/-- The based-vertex subcomplex `K(S^{k+2})` of `Sing S^{k+2}`. -/
noncomputable abbrev KSph : SSet.{0} := K (SphT (k + 1)) (SphereQuotient.south (k + 1))

/-- Its base vertex. -/
noncomputable abbrev aKSph : (KSph k) _⦋0⦌ := basePt (pt (T := SphT (k + 1)) (SphereQuotient.south (k + 1)))

/-- The inclusion `K(S^{k+2}) ⟶ Sing S^{k+2}`. -/
noncomputable abbrev KSphι : KSph k ⟶ toSSet.obj (SphT (k + 1)) :=
  (basedSubcomplex (pt (T := SphT (k + 1)) (SphereQuotient.south (k + 1)))).ι

/-- The quotient simplex `Δ^{k+2} → S^{k+2}` as a pointed simplex of `K(S^{k+2})`. -/
noncomputable def sigmaK : (KSph k).PtSimplex (k + 2) (aKSph k) := pullPt (sigma (k + 1))

/-- The comparison `q̂ : Δ[k+2]/∂Δ[k+2] ⟶ K(S^{k+2})`. -/
noncomputable abbrev qhat : sphereModel.{0} (k + 2) ⟶ KSph k := classify (sigmaK k)

/-- `q̂` followed by the inclusion is the classifying map of `σ`. -/
theorem qhat_ι : qhat k ≫ KSphι k = classify (sigma (k + 1)) := by
  rw [← cancel_epi (proj.{0} (k + 1 + 1)), ← Category.assoc, proj_classify, proj_classify]
  rfl

/-- `classify σ` is the adjoint of the homeomorphism `|Δ[k+2]/∂Δ[k+2]| ≅ S^{k+2}`. -/
theorem homEquiv_realizeSigma :
    sSetTopAdj.homEquiv _ _ (realizeSigma (k + 1)) = classify (sigma (k + 1)) :=
  Equiv.apply_symm_apply _ _

variable {C : Type u} [Category.{0} C] [Abelian C] [HasCoproducts.{0} C] [AB4OfSize.{0} C]
  [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C] (R : C)

/-- The classifying map of the quotient simplex, `Δ[k+2]/∂Δ[k+2] ⟶ Sing S^{k+2}`, induces
isomorphisms on simplicial homology. -/
theorem isIso_homologyMap_classify_sigma (d : ℕ) :
    IsIso (SSet.homologyMap (classify (sigma (k + 1))) R d) := by
  rw [← homEquiv_realizeSigma]
  exact isIso_homologyMap_adjoint R _ _ (realizeSigma (k + 1)) d

/-- **The comparison `q̂ : Δ[k+2]/∂Δ[k+2] ⟶ K(S^{k+2})` induces isomorphisms on simplicial
homology**, in every degree. -/
theorem isIso_homologyMap_qhat (d : ℕ) : IsIso (SSet.homologyMap (qhat k) R d) := by
  have h₁ : IsIso (SSet.homologyMap (KSphι k) R d) := isIso_homologyMap_K_Sph_ι (k + 1) R d
  have h₂ : IsIso (SSet.homologyMap (qhat k) R d ≫ SSet.homologyMap (KSphι k) R d) := by
    rw [← SSet.homologyMap_comp, qhat_ι]
    exact isIso_homologyMap_classify_sigma k R d
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (KSphι k) R d)

/-- **`H_{k+2}(K(S^{k+2}); R) ≅ R`.** -/
noncomputable def sphereHomologyIso : (KSph k).homology R (k + 2) ≅ R :=
  haveI := isIso_homologyMap_qhat k R (k + 2)
  (asIso (SSet.homologyMap (qhat k) R (k + 2))).symm ≪≫ homologyIso R k

/-- The class of the quotient simplex generates `H_{k+2}(K(S^{k+2}); R)`. -/
theorem hurewicz_sigmaK_sphereHomologyIso :
    hurewicz R (sigmaK k) ≫ (sphereHomologyIso k R).hom = 𝟙 R := by
  have := isIso_homologyMap_qhat k R (k + 2)
  rw [hurewicz_eq_homologyIso_inv]
  simp [sphereHomologyIso]

/-- **Singular homology of the sphere in the top degree: `H_{k+2}(Sing S^{k+2}; R) ≅ R`.** -/
noncomputable def singHomologyIso : (toSSet.obj (SphT (k + 1))).homology R (k + 2) ≅ R :=
  haveI := isIso_homologyMap_classify_sigma k R (k + 2)
  (asIso (SSet.homologyMap (classify (sigma (k + 1))) R (k + 2))).symm ≪≫ homologyIso R k

/-- The class of the quotient simplex `σ` generates `H_{k+2}(Sing S^{k+2}; R)`. -/
theorem hurewicz_sigma_singHomologyIso :
    hurewicz R (sigma (k + 1)) ≫ (singHomologyIso k R).hom = 𝟙 R := by
  have := isIso_homologyMap_classify_sigma k R (k + 2)
  rw [hurewicz_eq_homologyIso_inv]
  simp [singHomologyIso]

end General

/-! ## The integer degree -/

section Degree

variable (k : ℕ)

/-- **The homological degree** of a homotopy class of pointed `(k+2)`-simplices of `K(S^{k+2})`:
the integer of its Hurewicz class under `H_{k+2}(K(S^{k+2}); ℤ) ≅ ℤ`. -/
noncomputable def sphereDeg (c : HomotopyClasses (KSph k) (k + 2) (aKSph k)) : ℤ :=
  endInt (hurewiczClass Zc c ≫ (sphereHomologyIso k Zc).hom)

/-- The quotient simplex has degree `1`. -/
theorem sphereDeg_sigma : sphereDeg k (HomotopyClasses.mk (sigmaK k)) = 1 := by
  rw [sphereDeg, hurewiczClass_mk, hurewicz_sigmaK_sphereHomologyIso, endInt_id]

/-- The constant class has degree `0`. -/
theorem sphereDeg_one : sphereDeg k HomotopyClasses.one = 0 := by
  rw [sphereDeg, hurewiczClass_one, zero_comp, endInt_zero]

/-- The degree of a pointed simplex is read off its Hurewicz class. -/
theorem sphereDeg_mk (f : (KSph k).PtSimplex (k + 2) (aKSph k)) :
    sphereDeg k (HomotopyClasses.mk f) = endInt (hurewicz Zc f ≫ (sphereHomologyIso k Zc).hom) :=
  rfl

/-- The quotient class is not the constant class, in every dimension `≥ 2`, by degree. -/
theorem sigmaK_class_ne_one :
    HomotopyClasses.mk (sigmaK k) ≠ (HomotopyClasses.one : HomotopyClasses (KSph k) (k + 2) _) :=
  fun h => by
    have := congrArg (sphereDeg k) h
    rw [sphereDeg_sigma, sphereDeg_one] at this
    exact one_ne_zero this

end Degree

/-! ## The `S³` tetrahedra: the hypothesis of `degree_of_isIso` holds -/

section S3

/-- **`H₃(q̂; ℤ)` is an isomorphism**, for `q̂ = classify tetQ : Δ[3]/∂Δ[3] ⟶ K(S³)`. This is the
hypothesis of `degree_of_isIso` (section 47). -/
instance isIso_homologyMap_classify_tetQ : IsIso (SSet.homologyMap (classify tetQ) Zc 3) :=
  isIso_homologyMap_qhat 1 Zc 3

/-- `H_d(q̂; ℤ)` is an isomorphism in every degree. -/
theorem isIso_homologyMap_classify_tetQ' (d : ℕ) : IsIso (SSet.homologyMap (classify tetQ) Zc d) :=
  isIso_homologyMap_qhat 1 Zc d

/-- **The numerical degree on `K(S³)`, unconditionally.** There is a function on homotopy classes
of pointed tetrahedra of `K(S³)`, given by the Hurewicz class read through `H₃(q̂)⁻¹` and the
generator of `H₃(Δ[3]/∂Δ[3]; ℤ)`, with `deg [tetQ] = 1` and `deg [tetC] = 0`. -/
theorem degree_tet :
    ∃ deg : HomotopyClasses KS3 3 aK3 → ℤ,
      (∀ c, deg c = endInt (hurewiczClass Zc c ≫
        inv (SSet.homologyMap (classify tetQ) Zc 3) ≫ (homologyIso Zc 1).hom)) ∧
      deg (HomotopyClasses.mk tetQ) = 1 ∧ deg (HomotopyClasses.mk tetC) = 0 :=
  degree_of_isIso

/-- The same degree as `sphereDeg 1`. -/
theorem sphereDeg_tetQ : sphereDeg 1 (HomotopyClasses.mk tetQ) = 1 := sphereDeg_sigma 1

theorem sphereDeg_tetC : sphereDeg 1 (HomotopyClasses.mk tetC) = 0 := by
  rw [tetC_eq]; exact sphereDeg_one 1

/-- For every anodyne extension `j` and every extension `φ` of `q̂` along it (section 50), `H₃(φ; ℤ)`
is an isomorphism. -/
theorem isIso_extension {F : SSet.{0}} (j : sphereModel.{0} 3 ⟶ F)
    (hj : SSet.anodyneExtensions j) (φ : F ⟶ KS3) (hφ : j ≫ φ = classify tetQ) :
    IsIso (SSet.homologyMap φ Zc 3) :=
  (isIso_q_iff j hj φ hφ).1 inferInstance

end S3

end NaturalCoherence.SphereModel
