module

public import Cut

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal
noncomputable section
universe u
variable {X : SSet.{u}} {a : X _⦋0⦌} {S : π₀ X → Prop}
lemma atZero {B : SSet.{u}} (x : X _⦋0⦌) (b : B _⦋0⦌) :
    (const x : B ⟶ X).app _ b = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp
lemma fixes (h : S (π₀.mk a)) {n : ℕ} (f : X.PtSimplex (n+1) a) :
    f.map ≫ cut S a = f.map := by
  classical
  obtain ⟨z,hz⟩ := freelyNull_stdSimplex f.map
  have e := mapπ₀_eq_of_π₀_eq hz
  have v (x : (Δ[n+1] : SSet.{u}) _⦋0⦌) : π₀.mk (f.map.app _ x) = π₀.mk z :=
    by simpa only [mapπ₀_mk,atZero] using congrFun e (π₀.mk x)
  let p : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have w := v ((stdSimplex.δ 0).app _ p)
  change π₀.mk ((stdSimplex.δ 0 ≫ f.map).app _ p) = _ at w
  rw [PtSimplex.δ_map] at w
  rw [atZero] at w
  ext m x
  have h' : S ((toDiscπ₀ X).app m (f.map.app m x)) := by
    change S (π₀.mk (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op (f.map.app m x)))
    rw [← f.map.naturality_apply,v,← w]
    exact h
  exact if_pos h'

lemma fixesSphere (h : S (π₀.mk a)) {n : ℕ} (f : X.PtSimplex (n+1) a) :
    sphere f ≫ cut S a = sphere f := by
  refine SSet.boundary.hom_ext fun j => ?_
  rw [← Category.assoc]
  by_cases hj : j = 0
  · subst j; rw [ι_sphere_zero,fixes h]
  · rw [ι_sphere_of_ne _ j hj,const_comp]
    congr 1
    classical
    change (if S ((toDiscπ₀ X).app _ a) then a else (const a : X ⟶ X).app _ a) = a
    rw [toDiscπ₀_app_zero,ite_eq_left h]
end
end NaturalCoherence.PiTransfer

