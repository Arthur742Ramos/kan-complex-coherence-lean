module

public import Product

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.Actual
open QuasiCore SpaceWeakMaps
noncomputable section
universe u
def upSpace := (Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) (Type (u+1))).obj
  CategoryTheory.uliftFunctor.{u+1,u}
def self (T : Type u) :
    Ω T ≅ upSpace.obj (equivalences (disc T) (disc T) : SSet.{u}) :=
  (loops T).symm ≪≫ upSpace.mapIso (discreteEquivalencesIso T)
lemma cancel {A : SSet.{u+1}} {T : Type u} (d : disc (ULift.{u+1} (Equiv.Perm T)) ≅ A)
    (f : Equiv.Perm T) :
    (d.symm ≪≫ upSpace.mapIso (discreteEquivalencesIso T)).hom.app (op ⦋0⦌)
      (d.hom.app (op ⦋0⦌) (ULift.up f)) =
        ULift.up ((discreteEquivalencesIso T).hom.app (op ⦋0⦌) f) := by
  change ULift.up ((discreteEquivalencesIso T).hom.app (op ⦋0⦌)
    ((d.hom ≫ d.inv).app (op ⦋0⦌) (ULift.up f) : ULift.{u+1} (Equiv.Perm T)).down) = _
  rw [d.hom_inv_id]
  rfl

theorem self_point {T : Type u} (f : Equiv.Perm T) :
    (self T).hom.app (op ⦋0⦌) (point f) =
      ULift.up ((discreteEquivalencesIso T).hom.app (op ⦋0⦌) f) := cancel (loops T) f
end
end NaturalCoherence.Actual
