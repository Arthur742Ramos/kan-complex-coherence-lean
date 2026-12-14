module

public import NaturalCoherence.ActualSpheres
public import NaturalCoherence.SphereModelHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section


/-!
# The geometric realization of the sphere model is the sphere

For the simplicial sphere model `Δ[n+1]/∂Δ[n+1]` (`SphereModel.sphereModel (n + 1)`) and the
actual sphere `Sⁿ⁺¹ ⊆ ℝⁿ⁺²` (`ActualSpheres.SphT n`), the map

  `realizeSigma n : |Δ[n+1]/∂Δ[n+1]| ⟶ Sⁿ⁺¹`

adjoint (under Mathlib's `sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet`) to the classifying map
`classify (sigma n) : Δ[n+1]/∂Δ[n+1] ⟶ Sing Sⁿ⁺¹` of the quotient simplex is an isomorphism of
`TopCat`, i.e. a homeomorphism (`isIso_realizeSigma`, `realizeSigmaHomeo`).

The proof: `|proj| : |Δ[n+1]| → |Δ[n+1]/∂Δ[n+1]|` is surjective (realization preserves
epimorphisms), so the source is compact; `|proj| ≫ realizeSigma n` is, under Mathlib's
homeomorphism `|Δ[n+1]| ≃ₜ Δⁿ⁺¹`, the quotient map `q n` of `SphereQuotient.lean`, which is
surjective and injective away from the topological boundary; and `|proj|` collapses the
topological boundary to one point because `δ_j ≫ proj` factors through `Δ[0]`. A continuous
bijection from a compact space to a Hausdorff space is a homeomorphism.
-/

open CategoryTheory Simplicial SSet TopCat Convexity

noncomputable section

namespace NaturalCoherence

namespace SphereModel

open SphereQuotient SingularRelHomotopy SingularLoops ActualSpheres

/-- Adjoint of the classifying map of the quotient simplex `sigma n`. -/
noncomputable def realizeSigma (n : ℕ) :
    SSet.toTop.obj (sphereModel.{0} (n + 1)) ⟶ ActualSpheres.SphT n :=
  (sSetTopAdj.homEquiv _ _).symm (classify (ActualSpheres.sigma n))

theorem unit_realizeSigma (n : ℕ) :
    sSetTopAdj.unit.app _ ≫ TopCat.toSSet.map (realizeSigma n) =
      classify (ActualSpheres.sigma n) := by
  exact (sSetTopAdj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- Mathlib's homeomorphism `|Δ[k]| ≃ₜ Δᵏ`. -/
abbrev simplexHomeo (k : ℕ) :
    SSet.toTop.obj (Δ[k] : SSet.{0}) ≃ₜ StdSimplex ℝ (Fin (k + 1)) :=
  SimplexCategory.toTopHomeo ⦋k⦌

/-- The adjoint of a singular simplex `g : Δ[k] ⟶ Sing T` is, under `|Δ[k]| ≃ₜ Δᵏ`, the
continuous map `cont g`. -/
theorem homEquiv_symm_apply {T : TopCat.{0}} {k : ℕ} (g : Δ[k] ⟶ toSSet.obj T)
    (x : SSet.toTop.obj (Δ[k] : SSet.{0})) :
    (sSetTopAdj.homEquiv _ _).symm g x = cont g (simplexHomeo k x) := by
  obtain ⟨F, rfl⟩ := (sSetTopAdj.homEquiv _ _).surjective g
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
  have hu := sSetTopAdj_unit_app_app_down (Δ[k] : SSet.{0}) (Opposite.op ⦋k⦌)
    (yonedaEquiv (𝟙 (Δ[k] : SSet.{0})))
  rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id] at hu
  replace hu := hu.trans (Category.comp_id _)
  have hx : (SSet.toTopSimplex.inv.app ⦋k⦌) ((SSet.toTopSimplex.hom.app ⦋k⦌) x) = x := by
    change (SSet.toTopSimplex.hom.app ⦋k⦌ ≫ SSet.toTopSimplex.inv.app ⦋k⦌) x = x
    rw [Iso.hom_inv_id_app]
    rfl
  change F x = (((sSetTopAdj.unit.app (Δ[k] : SSet.{0})).app (Opposite.op ⦋k⦌)
    (yonedaEquiv (𝟙 (Δ[k] : SSet.{0})))).down ≫ F)
      ((SSet.toTopSimplex.hom.app ⦋k⦌) x)
  rw [hu]
  exact congrArg F hx.symm

/-- `|proj| ≫ realizeSigma n` is the quotient map `q n`. -/
theorem realizeSigma_proj (n : ℕ) (x : SSet.toTop.obj (Δ[n + 1] : SSet.{0})) :
    realizeSigma n (SSet.toTop.map (proj.{0} (n + 1)) x) = q n (simplexHomeo (n + 1) x) := by
  have h : SSet.toTop.map (proj.{0} (n + 1)) ≫ realizeSigma n =
      (sSetTopAdj.homEquiv _ _).symm (ActualSpheres.sigma n).map := by
    rw [realizeSigma, ← Adjunction.homEquiv_naturality_left_symm, proj_classify]
  have h2 := congrArg (fun f : SSet.toTop.obj (Δ[n + 1] : SSet.{0}) ⟶ SphT n => f x) h
  simp only at h2
  rw [homEquiv_symm_apply, cont_sigma] at h2
  exact h2

instance epi_proj (n : ℕ) : Epi (proj.{0} (n + 1)) := by
  have : ∀ k, Epi ((proj.{0} (n + 1)).app k) := fun k => by
    rw [CategoryTheory.epi_iff_surjective]
    rintro (_ | ⟨s, hs⟩)
    · let v : (Δ[n + 1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj _ :=
        mem_boundary_of_lt (Nat.succ_pos n) v
      have hs := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).map
        ((k.unop.const ⦋0⦌ 0).op) hv
      exact ⟨_, proj_app_of_mem _ hs⟩
    · exact ⟨s, proj_app_of_notMem s hs⟩
  exact NatTrans.epi_of_epi_app _

/-- The realization of the quotient map is surjective. -/
theorem toTop_proj_surjective (n : ℕ) :
    Function.Surjective (SSet.toTop.map (proj.{0} (n + 1))) :=
  (TopCat.epi_iff_surjective _).1 inferInstance

instance compactSpace_toTop_stdSimplex (k : ℕ) :
    CompactSpace (SSet.toTop.obj (Δ[k] : SSet.{0})) :=
  (simplexHomeo k).symm.compactSpace

instance compactSpace_toTop_sphereModel (n : ℕ) :
    CompactSpace (SSet.toTop.obj (sphereModel.{0} (n + 1))) :=
  (toTop_proj_surjective n).compactSpace (SSet.toTop.map (proj.{0} (n + 1))).hom.continuous

/-- The base point of the realization: the image of the unique point of `|Δ[0]|`. -/
def basePoint (n : ℕ) : SSet.toTop.obj (sphereModel.{0} (n + 1)) :=
  SSet.toTop.map (SSet.const (base : (sphereModel.{0} (n + 1)) _⦋0⦌) : Δ[0] ⟶ _) default

/-- `|proj|` sends the topological boundary to the base point. -/
theorem toTop_proj_of_mem_boundary (n : ℕ) (x : SSet.toTop.obj (Δ[n + 1] : SSet.{0}))
    (hx : simplexHomeo (n + 1) x ∈ boundarySet (n + 1)) :
    SSet.toTop.map (proj.{0} (n + 1)) x = basePoint n := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨z, hz⟩ := exists_map_succAbove_of_weights_eq_zero _ j hj
  have hx' : x = SSet.toTop.map (stdSimplex.δ j) ((simplexHomeo n).symm z) := by
    have : (simplexHomeo (n + 1)).symm (StdSimplex.map j.succAbove z) =
        SSet.toTop.map (stdSimplex.δ j) ((simplexHomeo n).symm z) :=
      SimplexCategory.toTopHomeo_symm_naturality_apply.{0} (SimplexCategory.δ j) z
    rw [← this]
    rw [hz, Homeomorph.symm_apply_apply]
  have hfac : stdSimplex.δ j ≫ proj.{0} (n + 1) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[0]) ≫
        (SSet.const (base : (sphereModel.{0} (n + 1)) _⦋0⦌) : Δ[0] ⟶ _) := by
    rw [comp_const]
    exact (taut.{0} (n + 1)).δ_map j
  rw [hx', ← CategoryTheory.comp_apply, ← Functor.map_comp, hfac, Functor.map_comp,
    CategoryTheory.comp_apply, basePoint]
  congr 1
  exact Subsingleton.elim _ _

theorem realizeSigma_surjective (n : ℕ) : Function.Surjective (realizeSigma n) := by
  intro y
  obtain ⟨z, rfl⟩ := q_surjective y
  refine ⟨SSet.toTop.map (proj.{0} (n + 1)) ((simplexHomeo (n + 1)).symm z), ?_⟩
  rw [realizeSigma_proj, Homeomorph.apply_symm_apply]

theorem realizeSigma_injective (n : ℕ) : Function.Injective (realizeSigma n) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := toTop_proj_surjective n a
  obtain ⟨b, rfl⟩ := toTop_proj_surjective n b
  rw [realizeSigma_proj, realizeSigma_proj] at hab
  rcases (q_eq_iff _ _).1 hab with h | ⟨ha, hb⟩
  · rw [(simplexHomeo (n + 1)).injective h]
  · rw [toTop_proj_of_mem_boundary n a ha, toTop_proj_of_mem_boundary n b hb]

theorem realizeSigma_bijective (n : ℕ) : Function.Bijective (realizeSigma n) :=
  ⟨realizeSigma_injective n, realizeSigma_surjective n⟩

/-- **The realization of `Δ[n+1]/∂Δ[n+1]` is the sphere `Sⁿ⁺¹`**: the adjoint of the
classifying map of the quotient simplex is an isomorphism of `TopCat` (a homeomorphism). -/
instance isIso_realizeSigma (n : ℕ) : IsIso (realizeSigma n) :=
  TopCat.isIso_of_bijective_of_isClosedMap _ (realizeSigma_bijective n)
    (realizeSigma n).hom.continuous.isClosedMap

/-- The homeomorphism `|Δ[n+1]/∂Δ[n+1]| ≃ₜ Sⁿ⁺¹`. -/
def realizeSigmaHomeo (n : ℕ) : SSet.toTop.obj (sphereModel.{0} (n + 1)) ≃ₜ Sph n :=
  TopCat.homeoOfIso (asIso (realizeSigma n))

@[simp] theorem realizeSigmaHomeo_apply (n : ℕ) (x : SSet.toTop.obj (sphereModel.{0} (n + 1))) :
    realizeSigmaHomeo n x = realizeSigma n x := rfl

end SphereModel

end NaturalCoherence
