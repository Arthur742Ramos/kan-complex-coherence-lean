module

public import Slice

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal QuasiCore PresheafKleisli
noncomputable section
universe u v
lemma first_mono {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌} (m : SimplexCategory) :
    Function.Injective ((LMap (nerve C) x y).map (SimplexCategory.const ⦋0⦌ m 0).op) := by
  intro a b h
  let F : ComposableArrows C (m.len+1) := a.val
  let G : ComposableArrows C (m.len+1) := b.val
  have t : F.δ₀ = G.δ₀ := a.property.2.trans b.property.2.symm
  have k := congrArg Subtype.val h
  let U : Fin 2 ⥤ Fin (m.len+2) := (SimplexCategory.toCat.map (shiftHom (SimplexCategory.const ⦋0⦌ m 0))).toFunctor
  change U ⋙ F = U ⋙ G at k
  apply Subtype.ext
  refine ComposableArrows.ext_succ (F := F) (G := G) (CategoryTheory.Functor.congr_obj k 0) t ?_
  exact CategoryTheory.Functor.congr_hom k (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

def discreteOfFirst {X : SSet.{u}} (h : ∀ m : SimplexCategory,
    Function.Injective (X.map (SimplexCategory.const ⦋0⦌ m 0).op)) :
    disc (X _⦋0⦌) ≅ X := by
  let f : disc (X _⦋0⦌) ⟶ X := discTo id
  haveI : ∀ m, IsIso (f.app m) := by
    intro m
    rw [isIso_iff_bijective]
    let i := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    have e (x : X _⦋0⦌) : X.map i (f.app m x) = x :=
      ((f.naturality_apply i x).symm.trans (discTo_app_zero id x))
    exact ⟨fun a b w => (e a).symm.trans ((congrArg (X.map i) w).trans (e b)),
      fun x => ⟨X.map i x,h m.unop (e _)⟩⟩
  letI := NatIso.isIso_of_isIso_app f
  exact asIso f

def twoLoops : disc (ULift.{u+1} (Equiv.Perm (ULift.{u} Bool))) ≅
    LMap (nerve DiscSpaces.{u}) twoV twoV := by
  let e : ULift.{u+1} (Equiv.Perm (ULift.{u} Bool)) ≃ (LMap (nerve DiscSpaces.{u}) twoV twoV) _⦋0⦌ := Equiv.ulift.trans (lmapAutTwoEquiv.{u}.trans autTwoEquiv).symm
  let i : disc (ULift.{u+1} (Equiv.Perm (ULift.{u} Bool))) ≅
      disc ((LMap (nerve DiscSpaces.{u}) twoV twoV) _⦋0⦌) :=
    NatIso.ofComponents (fun _ => e.toIso) (by intros; rfl)
  exact i ≪≫ discreteOfFirst (X := LMap (nerve DiscSpaces.{u}) twoV twoV) (fun m => first_mono m)
end
end NaturalCoherence.PiTransfer

