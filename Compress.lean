module

public import Good

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalClosed
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps HomotopyDiagonal QuasiCore
noncomputable section
universe u
abbrev N := nerve (Core (Type u))
def into : W.{u} ⟶ (core N.{u} : SSet.{u+1}) where
  app n := ↾fun x => ⟨(nerveMap components).app n x,fun _ => SpaceWeakMaps.invertible (Edge.mk' _)⟩
  naturality := by intros; ext x; rfl
def proj : Z.{u} ⟶ N.{u} :=
  (lift (ChosenKan.ofKanComplex (core N : SSet.{u+1})) into).hom ≫ (core N).ι
lemma proj_spec : unit W.{u} ≫ proj = nerveMap components := by
  unfold proj
  erw [← Category.assoc,unit_lift]
  rfl

def sectionMap : N.{u} ⟶ Z.{u} := nerveMap discrete ≫ unit W
def keep : π₀ Z.{u} → Prop :=
  good ∘ (Equiv.ofBijective _ (mapπ₀_unit_bijective (A := W))).symm
lemma keep_spec : keep ∘ mapπ₀ (unit W.{u}) = good := by
  funext x
  exact congrArg good ((Equiv.ofBijective _ (mapπ₀_unit_bijective (A := W))).symm_apply_apply x)
def retain (a : W.{u} _⦋0⦌) := cut keep ((unit W).app _ a)
lemma retain_spec (a : W.{u} _⦋0⦌) : unit W ≫ retain a = cut good a ≫ unit W := by
  unfold retain
  rw [← cut_comm,keep_spec]

lemma compress (a : W.{u} _⦋0⦌) (h : good (π₀.mk a)) :
    π₀.mk (vtx (retain a)) = π₀.mk (vtx (retain a ≫ proj ≫ sectionMap)) := by
  apply mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne (unit W) (unit_anodyne W))
  have eq := congrArg (mapπ₀ ((MonoidalClosed.pre (inside a h)).app W))
    (π₀_eq_of_homotopy (nerveSlide shrink))
  have eq' := congrArg (mapπ₀ ((ihom W).map (unit W))) eq
  simp only [mapπ₀_mk,pre_app_vtx,ihom_map_vtx] at eq'
  simp only [mapπ₀_mk,pre_app_vtx]
  rw [← Category.assoc,retain_spec,Category.assoc,← Category.assoc (unit W),proj_spec]
  exact eq'
end
end NaturalCoherence.PiTransfer

