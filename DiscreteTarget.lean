module

public import Skeleton

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
namespace NaturalCoherence.TensorTest
open Localized
noncomputable section
universe u v w
variable {C : Type w} [Category.{v} C] (L : SSet.{u} ⥤ C) [L.IsLocalization weak]
variable {X Y : SSet.{u}}
lemma inverted (i : X ⟶ Y) (h : Function.Bijective (mapπ₀ i)) :
    IsIso ((P L).map (L.map i)) := by
  let a := Localization.fac pi inverts L
  haveI : IsIso (pi.map i) := (isIso_iff_bijective _).mpr h
  have eq : (P L).map (L.map i) = a.hom.app X ≫ pi.map i ≫ a.inv.app Y := by
    rw [← Category.assoc,← a.hom.naturality,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
    rfl
  rw [eq]
  infer_instance

theorem extend (i : X ⟶ Y) (h : Function.Bijective (mapπ₀ i)) (T : Type u)
    (g : L.obj X ⟶ L.obj (disc T)) : ∃ f : L.obj Y ⟶ L.obj (disc T), L.map i ≫ f = g := by
  let R := P L ⋙ D ⋙ L
  haveI := inverted L i h
  haveI : IsIso (R.map (L.map i)) :=
    show IsIso ((D ⋙ L).map ((P L).map (L.map i))) from inferInstance
  haveI : IsIso ((liftθ L).app (L.obj (disc T))) := by
    change IsIso ((liftθ L).app (L.obj (D.obj T)))
    rw [formula]
    infer_instance
  refine ⟨(liftθ L).app (L.obj Y) ≫ inv (R.map (L.map i)) ≫ R.map g ≫
    inv ((liftθ L).app (L.obj (disc T))), ?_⟩
  have h1 : L.map i ≫ (liftθ L).app (L.obj Y) = (liftθ L).app (L.obj X) ≫ R.map (L.map i) :=
    (liftθ L).naturality _
  have h2 : g ≫ (liftθ L).app (L.obj (disc T)) = (liftθ L).app (L.obj X) ≫ R.map g :=
    (liftθ L).naturality _
  rw [← Category.assoc,h1,Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,
    ← h2,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
end
end NaturalCoherence.TensorTest

