module

public import Endpoint
public import NaturalCoherence.SphereDegreeHopf
public import NaturalCoherence.SphereLowHomotopy

@[expose] public section

open CategoryTheory Simplicial SSet TopCat
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open BasedSphereExamples ActualSpheres Based Geometric SphereUnitors SphereTwoPi SphereModel
noncomputable section
abbrev south2 : SphT 1 := SphereQuotient.south 1

lemma lastDegree {p q r : KS.PtSimplex 2 aK} (m : PtSimplex.MulStruct p q r (Fin.last 1)) :
    degK (HomotopyClasses.mk r) = degK (HomotopyClasses.mk p) + degK (HomotopyClasses.mk q) := by
  have h := degK_alternating₃ m.map .const q r p
    (m.δ_map_of_lt 0 (by rw [Fin.lt_def]; decide))
    m.δ_castSucc_castSucc_map m.δ_succ_castSucc_map m.δ_succ_succ_map
  have h0 : degK (HomotopyClasses.mk (RelativeMorphism.const : KS.PtSimplex 2 aK)) = 0 := degK_const_sigma.1
  rw [h0] at h
  omega

def degree : C south2 1 ≃ ℤ := degK

def integerGroup : π_ 2 (Real south2) (vertex south2) ≃* Multiplicative ℤ where
  toEquiv := ((source south2 1).symm.trans degree).trans Multiplicative.ofAdd
  map_mul' u v := by
    obtain ⟨α,rfl⟩ := (source south2 1).surjective u
    obtain ⟨β,rfl⟩ := (source south2 1).surjective v
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    obtain ⟨r,⟨m⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last 1)
    obtain ⟨l⟩ := sendMul (sSetTopAdj.unit.app (K south2)) (vEq south2) m
    have h : source south2 1 (HomotopyClasses.mk r) =
        source south2 1 (HomotopyClasses.mk p) * source south2 1 (HomotopyClasses.mk q) := mul l
    let e := source south2 1
    let P := HomotopyClasses.mk p
    let Q := HomotopyClasses.mk q
    change Multiplicative.ofAdd (degree (e.symm (e P * e Q))) =
      Multiplicative.ofAdd (degree (e.symm (e P))) * Multiplicative.ofAdd (degree (e.symm (e Q)))
    change e (HomotopyClasses.mk r) = e P * e Q at h
    rw [← h,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact congrArg Multiplicative.ofAdd (lastDegree m)

theorem circleZero (z : CoveringLift.S1) : Subsingleton (π_ 2 (Real z) (vertex z)) :=
  (source z 1).subsingleton_congr.mp (CoveringLift.subsingleton_homotopyClasses_basedCircle 0 z)
theorem threeZero (z : SphT 2) : Subsingleton (π_ 2 (Real z) (vertex z)) :=
  (source z 1).subsingleton_congr.mp
    ((homotopyClassesEquiv (pt z) 1).subsingleton_congr.mpr (ActualSpheres.S3.pi2_trivial _))
end
end NaturalCoherence.Stick
