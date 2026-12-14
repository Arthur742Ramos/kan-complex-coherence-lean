module

public import Higher

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalClosed Limits
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps HomotopyDiagonal PresheafKleisli
noncomputable section
universe u
def label : 𝟭 (Core (Type u)) ⟶ discrete ⋙ components where
  app T := ⟨(discretePi T.of).toIso⟩
  naturality _ _ _ := by apply Core.hom_ext; rfl

def sectionProj : SSet.Homotopy (𝟙 N.{u}) (sectionMap ≫ proj) := by
  unfold sectionMap
  rw [Category.assoc,proj_spec]
  exact nerveSlide label

def pair : W.{u} _⦋0⦌ := nerveEquiv.symm (discrete.obj two)
lemma pairGood : good (π₀.mk pair.{u}) := good_discrete two

lemma idempotent : retain pair.{u} ≫ retain pair = retain pair := by
  classical
  ext n x
  let a := (unit W).app _ pair.{u}
  change (cut keep a).app n (if keep ((toDiscπ₀ Z).app n x) then x else (const a : Z ⟶ Z).app n x) =
    (if keep ((toDiscπ₀ Z).app n x) then x else (const a : Z ⟶ Z).app n x)
  split
  · exact if_pos (by assumption)
  · exact congrArg (fun g : Z ⟶ Z => g.app n x) (show (const a : Z ⟶ Z) ≫ cut keep a = const a by
      rw [const_comp]
      congr 1
      change (if keep ((toDiscπ₀ Z).app _ a) then a else (const a : Z ⟶ Z).app _ a) = a
      rw [atZero]; simp)

lemma section_fixed : sectionMap.{u} ≫ retain pair = sectionMap := by
  unfold sectionMap
  rw [Category.assoc,retain_spec,← Category.assoc]
  suffices nerveMap discrete.{u} ≫ cut good pair = nerveMap discrete by rw [this]
  classical
  ext n x
  let y := (nerveMap discrete.{u}).app n x
  have h : good ((toDiscπ₀ W).app n y) :=
    good_discrete ((show ComposableArrows (Core (Type u)) n.unop.len from x).obj 0)
  exact if_pos h

abbrev Selected := equalizer (retain pair.{u}) (𝟙 _)
abbrev incS : Selected.{u} ⟶ Z.{u} := equalizer.ι _ _
def retS : Z.{u} ⟶ Selected.{u} := equalizer.lift _ (idempotent.trans (Category.comp_id _).symm)
lemma splitS : retS.{u} ≫ incS = retain pair := equalizer.lift_ι _ _
lemma inc_fixed : incS.{u} ≫ retain pair = incS :=
  (equalizer.condition _ _).trans (Category.comp_id _)
lemma ret_id : incS.{u} ≫ retS = 𝟙 _ := by
  rw [← cancel_mono incS,Category.assoc,splitS,inc_fixed,Category.id_comp]
end
end NaturalCoherence.PiTransfer

