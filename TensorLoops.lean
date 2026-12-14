module

public import Trivial
public import LoopClasses

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.TensorTest
open QuasiCore Localized CorePi
noncomputable section
universe u
variable {Q : SSet.{u+1}} [Q.Quasicategory] (L : SSet.{u} ⥤ Ho Q) [L.IsLocalization weak]
def permutations : π₀ (Loops (point L)) ≃ Equiv.Perm (ULift.{u} Bool) :=
  (classes (point L)).trans ((Localized.group L).toEquiv.trans SpaceWeakMaps.pairGroup.symm.toEquiv)
theorem discreteLoops (E : Cells L) :
    (MorphismProperty.monomorphisms SSet.{u+1}).rlp (toDiscπ₀ (Loops (point L))) := by
  refine trivial (loopsFlat L E) (fun p q h => path (point L) ?_)
  exact congrArg (classes (point L)) h

theorem high (E : Cells L) (n : ℕ) :
    Subsingleton (HomotopyClasses (V Q) (n+2) (point L)) := by
  have key (f : (V Q).PtSimplex (n+2) (point L)) : HomotopyClasses.mk f = HomotopyClasses.one := by
    
    obtain ⟨ρ⟩ := (sphere_extends_iff (ptLMap (n+1) f)).1
      (loopsFlat L E n (sphere (ptLMap (n+1) f)))
    obtain ⟨τ⟩ := relStruct₀_of_lmap f ρ
    exact (Quot.sound ⟨τ⟩).symm
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  exact (key a).trans (key b).symm

theorem highAtPoint (E : Cells L) (n : ℕ) :
    Subsingleton (HomotopyClasses (H Q) (n+2) (mark L)) := by
  let i := PresheafEvaluation.atPoint Q
  have e : i.hom.app _ (mark L) = point L := (i.app (op ⦋0⦌)).inv_hom_id_apply _
  letI := high L E n
  exact Function.Injective.subsingleton (SplitClasses.bij (n := n+1) i.hom e
    i.inv i.hom_inv_id (by rw [i.inv_hom_id])).1
end
end NaturalCoherence.TensorTest

