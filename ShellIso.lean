module

public import Radial
public import OrderCases
public import AutomaticCoherence.ThinStandardBoundary

@[expose] public section

open Simplicial CategoryTheory Limits SSet SimplexCategory
namespace NaturalCoherence.Pointed
open ActualSpheres SphereQuotient QuasiCore CHPOBridge
noncomputable section
def barycentric (n : ℕ) : simplexCoordinateBoundary (n+2) ≃ₜ Shell n := by
  refine (toTopObjHomeoStdSimplex (mk (n+2))).subtype ?_
  intro x
  change (∃ i, x.val i = 0) ↔ ∃ i, (x.val i : ℝ) = 0
  simp

def boundarySphere (n : ℕ) : SphT n ≅ SSet.toTop.obj (∂Δ[n+2] : SSet.{0}) :=
  (TopCat.isoOfHomeo (((standardThinBoundaryHomeomorph.{0} (n+2)).trans
    ((barycentric n).trans (radialHomeo n))).symm) :
    SphT n ≅ SSet.nnToTop.obj (∂Δ[n+2] : SSet.{0})) ≪≫ SSet.nnToTopIso.app _

theorem boundaryUnconditional (X : SSet.{0}) (h : IsHPO X) (n : ℕ) :
    IsEmpty ((core X : SSet.{0}) ≅
      (TopCat.toSSet.obj (SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) ⨿ Δ[0])) :=
  boundary X h n (boundarySphere n)
end
end NaturalCoherence.Pointed
#print axioms NaturalCoherence.Pointed.boundaryUnconditional
