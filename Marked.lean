module

public import SphereGroups
public import AutomaticCoherence.RealizationUnitFaithfulSimplex
public import AutomaticCoherence.OrdinaryNativeIso
public import NaturalCoherence.Recipes

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Opposite
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Pointed
open HigherLambdaModel.Lambda.ExtensionalKan
noncomputable section
set_option maxHeartbeats 800000
variable (X : SSet.{0})
abbrev native := (ordinaryNative X).realization
def changeModel : native X ≅ SSet.toTop.obj X :=
  SSet.nnToTop.mapIso (ordinaryNativeIso X) ≪≫ SSet.nnToTopIso.app X

lemma unitZero (Y : SSet.{0}) (y : Y _⦋0⦌) :
    (SSet.nnToTopIso.app Y).hom (ordinaryCharacteristic Y ⦋0⦌ y (ULift.up (default : (SimplexCategory.mk 0).toTopObj))) =
    TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y) := by
  rw [sSetTopAdj_unit_app_eq]
  let z := (nnSSetTopAdj.unit.app Y).app _ y
  have h : (SSet.nnToTop.obj Y).nnToSSetObjEquiv _ z = Y.characteristicMapAt ⦋0⦌ y :=
    SSet.realizationUnit_characteristic Y 0 y
  let t : (SimplexCategory.mk 0).toTopObj := ((SimplexCategory.nnToTopIso.{0}.inv.app ⦋0⦌) (ULift.up default)).down
  change _ = (SSet.nnToTopIso.app Y).hom (((SSet.nnToTop.obj Y).nnToSSetObjEquiv _ z) t)
  rw [h,show t = default from Subsingleton.elim _ _]
  rfl

lemma moveV {Y Z : SSet.{0}} (i : Y ⟶ Z) (y : Y _⦋0⦌) :
    (SSet.nnToTop.map i) (ordinaryCharacteristic Y ⦋0⦌ y
      (ULift.up (default : (SimplexCategory.mk 0).toTopObj))) =
    ordinaryCharacteristic Z ⦋0⦌ (i.app _ y)
      (ULift.up (default : (SimplexCategory.mk 0).toTopObj)) := by
  have e : ordinaryCharacteristic Y ⦋0⦌ y ≫ SSet.nnToTop.map i =
      ordinaryCharacteristic Z ⦋0⦌ (i.app _ y) := by
    unfold ordinaryCharacteristic
    rw [Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun g : SimplexCategory.nnToTop.obj ⦋0⦌ ⟶ SSet.nnToTop.obj Z =>
    g (ULift.up (default : (SimplexCategory.mk 0).toTopObj))) e

lemma base (a : X _⦋0⦌) :
    (changeModel X).hom ((ordinaryNative X).realizedVertex a) =
      TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ a) := by
  rw [← unitZero]
  let i := ordinaryNativeIso X
  let y := ((ordinaryNative X).ordinaryDegree 0).symm a
  have e := moveV i.hom y
  have h : i.hom.app _ y = a := ((ordinaryNative X).ordinaryDegree 0).apply_symm_apply a
  rw [h] at e
  exact congrArg (SSet.nnToTopIso.app X).hom e

lemma chosen_model (C : ChosenKan.{0}) : C.toNSSet = ordinaryNative C.X := rfl
end
end NaturalCoherence.Pointed
