module

public import Slice

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps
noncomputable section
universe u
variable {X Y : SSet.{u}}
open Classical in
def cut (S : π₀ X → Prop) (a : X _⦋0⦌) : X ⟶ X where
  app n := ↾fun s => if S ((toDiscπ₀ X).app n s) then s else (const a : X ⟶ X).app n s
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext; intro s
    have e : (toDiscπ₀ X).app m (X.map f s) = (toDiscπ₀ X).app n s :=
      (toDiscπ₀ X).naturality_apply f s
    change (if S ((toDiscπ₀ X).app m (X.map f s)) then X.map f s else (const a : X ⟶ X).app m (X.map f s)) =
      X.map f (if S ((toDiscπ₀ X).app n s) then s else (const a : X ⟶ X).app n s)
    rw [e]
    split
    · rfl
    · exact (const a : X ⟶ X).naturality_apply f s

lemma cut_comm (S : π₀ Y → Prop) (f : X ⟶ Y) (a : X _⦋0⦌) :
    cut (S ∘ mapπ₀ f) a ≫ f = f ≫ cut S (f.app _ a) := by
  classical
  ext n x
  have e : (toDiscπ₀ Y).app n (f.app n x) = mapπ₀ f ((toDiscπ₀ X).app n x) :=
    congrArg (π₀.mk (X := Y)) (f.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm
  change f.app n (if S (mapπ₀ f ((toDiscπ₀ X).app n x)) then x else (const a : X ⟶ X).app n x) =
    (if S ((toDiscπ₀ Y).app n (f.app n x)) then f.app n x else (const (f.app _ a) : Y ⟶ Y).app n (f.app n x))
  rw [e]
  split
  · rfl
  · exact congrArg (fun g : X ⟶ Y => g.app n x) (const_comp a f)

def good : π₀ (nerve Space.{u}) → Prop :=
  π₀.lift (fun x => IsSetSpace (nerveEquiv x)) (by
    intro x y e
    obtain ⟨a,rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b,rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f,rfl⟩ := nerve.edgeMk_surjective e
    exact propext (isSet_iff f))
end
end NaturalCoherence.PiTransfer

