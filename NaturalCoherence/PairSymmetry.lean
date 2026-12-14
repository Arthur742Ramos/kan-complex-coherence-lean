module

public import NaturalCoherence.DiscreteMapping
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Data.Fintype.Perm

@[expose] public section


open CategoryTheory SSet
namespace NaturalCoherence.SpaceWeakMaps
noncomputable section
universe u

theorem perm_card : Nat.card (Equiv.Perm (ULift.{u} Bool)) = 2 := by
  rw [Nat.card_congr (Equiv.permCongr Equiv.ulift), Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

def pairGroup : Equiv.Perm (ULift.{u} Bool) ≃* Multiplicative (ZMod 2) := by
  have h := (zmodCyclicMulEquiv (isCyclic_of_prime_card perm_card.{u})).symm
  rw [perm_card] at h
  exact h

def pairSpace :
    (equivalences (disc (ULift.{u} Bool)) (disc (ULift.{u} Bool)) : SSet.{u}) ≅
      disc (ULift.{u} (Multiplicative (ZMod 2))) :=
  (discreteEquivalencesIso _).symm ≪≫
    NatIso.ofComponents (fun _ => (pairGroup.toEquiv.trans Equiv.ulift.symm).toIso)
      (by intros; rfl)

end
end NaturalCoherence.SpaceWeakMaps
