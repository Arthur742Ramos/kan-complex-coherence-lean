module

public import NaturalCoherence.CoreComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

@[expose] public section

open CategoryTheory Limits SSet Simplicial MonoidalClosed CartesianMonoidalCategory MonoidalCategory
namespace NaturalCoherence.PresheafEvaluation
open QuasiCore CoreComponents
noncomputable section
universe u
variable {X Y : SSet.{u}}

def mapCore (f : X ⟶ Y) : (core X : SSet.{u}) ⟶ (core Y : SSet.{u}) where
  app n := ↾fun s => ⟨f.app n s.val, fun g => by
    rw [← NatTrans.naturality_apply f g.op s.val]
    exact isInvEdge_map f (s.property g)⟩
  naturality n m g := by ext x; apply Subtype.ext; exact NatTrans.naturality_apply f g x.val

def coreIso (f : X ≅ Y) : (core X : SSet.{u}) ≅ (core Y : SSet.{u}) where
  hom := mapCore f.hom
  inv := mapCore f.inv
  hom_inv_id := by ext n x; apply Subtype.ext; exact (f.app n).hom_inv_id_apply x.val
  inv_hom_id := by ext n x; apply Subtype.ext; exact (f.app n).inv_hom_id_apply x.val

def evaluation (t : IsTerminal X) (S : SSet.{u}) : (ihom X).obj S ≅ S :=
  ((internalHom.mapIso (isTerminalTensorUnit.uniqueUpToIso t).op).app S) ≪≫
    (unitNatIso.app S).symm

/-- Space-valued Kleisli hom formula, parameterized by the target of values.
It makes sense before choosing a particular presentation of spaces. -/
abbrev homSpace (C D S : SSet.{u}) : SSet.{u} :=
  (core ((ihom C).obj ((ihom D.op).obj S)) : SSet.{u})

def atTerminal (t : IsTerminal X) (r : IsTerminal Y) (S : SSet.{u}) :
    homSpace X Y S ≅ (core S : SSet.{u}) :=
  coreIso (evaluation t _ ≪≫ evaluation
    (IsTerminal.isTerminalObj SSet.opEquivalence.functor Y r) S)

def atPoint (S : SSet.{u}) :
    homSpace Δ[0] Δ[0] S ≅ (core S : SSet.{u}) :=
  atTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ S
end
end NaturalCoherence.PresheafEvaluation
