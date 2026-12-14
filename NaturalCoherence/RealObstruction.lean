module

public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Topology.Homotopy.Contractible
public import NaturalCoherence.QuasiCore
public import NaturalCoherence.FixedDim

@[expose] public section

open CategoryTheory SSet Simplicial
open NaturalCoherence.HomotopyDiagonal
namespace NaturalCoherence.RealObstruction
universe u
variable {X : SSet.{u}} [KanComplex X] {n : ℕ}

theorem free_unit {A : SSet.{u}} (b : A ⟶ X) :
    FreelyNull (b ≫ sSetTopAdj.unit.app X) ↔ FreelyNull b := by
  constructor
  · intro h
    obtain ⟨g, ⟨H⟩, -⟩ := AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence X
    have he := congrArg (mapπ₀ ((MonoidalClosed.pre b).app _)) (π₀_eq_of_homotopy H)
    simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id] at he
    have hh := h.comp g
    rw [Category.assoc] at hh
    exact FreelyNull.of_π₀_eq he hh
  · exact fun h => h.comp _

theorem realizedExtension (b : (∂Δ[n] : SSet.{u}) ⟶ X) :
    FreelyNull b ↔ ∃ σ : SSet.toTop.obj (Δ[n] : SSet.{u}) ⟶ SSet.toTop.obj X,
      SSet.toTop.map ∂Δ[n].ι ≫ σ = SSet.toTop.map b := by
  let _ : KanComplex ((SSet.toTop ⋙ TopCat.toSSet).obj X) := inferInstanceAs (KanComplex (TopCat.toSSet.obj (SSet.toTop.obj X)))
  rw [← free_unit b, ← extends_iff_freelyNull]
  constructor
  · rintro ⟨s,e⟩
    refine ⟨(sSetTopAdj.homEquiv _ _).symm s, ?_⟩
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [sSetTopAdj.homEquiv_naturality_left, Equiv.apply_symm_apply, e]
    rw [sSetTopAdj.homEquiv_unit]; exact sSetTopAdj.unit.naturality b
  · rintro ⟨s,e⟩
    refine ⟨sSetTopAdj.homEquiv _ _ s, ?_⟩
    rw [← sSetTopAdj.homEquiv_naturality_left, e]
    rw [sSetTopAdj.homEquiv_unit]; exact (sSetTopAdj.unit.naturality b).symm

theorem filler_iff_extension {A : SSet.{u}} (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔
    ∃ σ : SSet.toTop.obj (Δ[n] : SSet.{u}) ⟶ SSet.toTop.obj (free A).X,
      SSet.toTop.map ∂Δ[n].ι ≫ σ = SSet.toTop.map b :=
  (exists_naturalFiller_iff_freelyNull b).trans (realizedExtension b)


open Convexity
open scoped unitInterval
theorem simplex_null (n : ℕ) :
    (ContinuousMap.id (SSet.toTop.obj (Δ[n] : SSet.{u}))).Nullhomotopic := by
  let e := SimplexCategory.toTopHomeo.{u} ⦋n⦌
  let p : StdSimplex ℝ (Fin (n+1)) := StdSimplex.single 0
  refine ⟨e.symm p, ⟨{ toFun := fun z => e.symm (convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1 (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (e z.2) p)
                       continuous_toFun := ?_
                       map_zero_left := ?_
                       map_one_left := ?_ }⟩⟩
  · apply e.symm.continuous.comp
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    unfold Function.comp
    refine continuous_pi (fun i => ?_)
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · intro x; simp
  · intro x; simp

theorem of_null {A : SSet.{u}} (b : A ⟶ X) (h : (SSet.toTop.map b).hom.Nullhomotopic) :
    FreelyNull b := by
  obtain ⟨p, ⟨H⟩⟩ := h
  have H' : TopCat.Homotopy (SSet.toTop.map b) (TopCat.const p) := H
  have he := congrArg (mapπ₀ ((MonoidalClosed.pre (sSetTopAdj.unit.app A)).app _))
    (π₀_eq_of_homotopy H'.toSSet)
  simp only [mapπ₀_mk, pre_app_vtx, TopCat.toSSet_map_const, SSet.comp_const] at he
  apply (free_unit b).mp
  erw [sSetTopAdj.unit.naturality b]
  exact ⟨_, he⟩

theorem filler_iff_null {A : SSet.{u}} (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔ (SSet.toTop.map b).hom.Nullhomotopic := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (filler_iff_extension b).mp h
    rw [← hs]
    exact ((simplex_null n).comp_right s.hom).comp_left (SSet.toTop.map ∂Δ[n].ι).hom
  · exact fun h => (exists_naturalFiller_iff_freelyNull b).mpr (of_null b h)


theorem all_iff_realized_classes {A : SSet.{u}} :
    (∀ b : UniformBoundary A (n+1), ∃ ω, IsNaturalFiller b ω) ↔
    ∀ x : (TopCat.toSSet.obj (SSet.toTop.obj (free A).X)) _⦋0⦌,
      Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SSet.toTop.obj (free A).X)) n x) := by
  rw [forall_exists_naturalFiller_iff_extends, ← forall_extends_iff_subsingleton]
  constructor
  · exact QuasiCore.realization_spheres_extend
  · intro h b
    rw [extends_iff_freelyNull, ← free_unit b]
    exact (extends_iff_freelyNull (Z := TopCat.toSSet.obj (SSet.toTop.obj (free A).X)) _).mp (h _)
end NaturalCoherence.RealObstruction
