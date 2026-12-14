module

public import SplitClasses
public import Compress
public import Cosk
public import Fix

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalClosed
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps SpaceWeakMaps.Covariant
noncomputable section
universe u
theorem higher (a : W.{u} _⦋0⦌) (ha : good (π₀.mk a)) (n : ℕ) :
    Subsingleton (HomotopyClasses Z (n+2) ((unit W).app (Opposite.op ⦋0⦌) a)) := by
  rw [subsingleton_homotopyClasses_iff]
  intro f
  rw [← sphere_extends_iff,extends_iff_freelyNull]
  have hk : keep (π₀.mk ((unit W).app (Opposite.op ⦋0⦌) a)) :=
    Eq.mpr (congrFun keep_spec (π₀.mk a)) ha
  have hfix : sphere f ≫ retain a = sphere f := fixesSphere hk f
  have eq := congrArg (mapπ₀ ((MonoidalClosed.pre (sphere f)).app Z)) (compress a ha)
  simp only [mapπ₀_mk,pre_app_vtx,← Category.assoc,hfix] at eq
  obtain ⟨g,hg⟩ := nerveExtend (n := n) (sphere f ≫ proj)
  have hn : FreelyNull (sphere f ≫ proj) := hg ▸ (freelyNull_stdSimplex g).precomp (∂Δ[n+3]).ι
  exact FreelyNull.of_π₀_eq eq.symm (hn.comp sectionMap)

theorem moduleHigher (n : ℕ) :
    Subsingleton (HomotopyClasses (profunctorHom star.{u} star.{u}) (n+2)
      ((unit (nerve (Modules star.{u} star.{u}))).app _
        (nerveEquiv.symm ((overPoint terminalBase).obj (discrete.obj ⟨ULift.{u} Bool⟩))))) := by
  let T : Core (Type u) := ⟨ULift.{u} Bool⟩
  have h := higher (nerveEquiv.symm (discrete.obj T)) (good_discrete T) n
  let x := nerveEquiv.symm ((overPoint terminalBase).obj (discrete.obj T))
  have hv : pointIso.hom.app (Opposite.op ⦋0⦌) ((unit (nerve (Modules star star))).app (Opposite.op ⦋0⦌) x) =
      (unit W).app (Opposite.op ⦋0⦌) (nerveEquiv.symm (discrete.obj T)) := by
    exact congrArg (fun g : nerve (Modules star.{u} star.{u}) ⟶ Z => g.app (Opposite.op ⦋0⦌) x)
      (send_unit (nerveMap (Covariant.forget terminalBase)))
  letI := h
  exact Function.Injective.subsingleton (SplitClasses.bij (n := n+1) pointIso.hom hv
    pointIso.inv pointIso.hom_inv_id (by rw [pointIso.inv_hom_id])).1
end
end NaturalCoherence.PiTransfer

