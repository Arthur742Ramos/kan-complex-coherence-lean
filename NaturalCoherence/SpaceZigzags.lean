module

public import NaturalCoherence.ComponentTest
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

@[expose] public section


/-! The groupoid completion of the weak maps of spaces.
In the components of discrete spaces every zigzag is detected by π₀. -/
open CategoryTheory SSet Simplicial
universe u
namespace NaturalCoherence.SpaceWeakMaps
noncomputable section

def Test {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (Z : SSet.{u}) [KanComplex Z],
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre f).app Z))

lemma pre_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (W : SSet.{u}) :
    mapπ₀ ((MonoidalClosed.pre (f ≫ g)).app W) =
    mapπ₀ ((MonoidalClosed.pre f).app W) ∘ mapπ₀ ((MonoidalClosed.pre g).app W) := by
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  exact funext (mapπ₀_comp_apply _ _)

def IsSetSpace (X : Space.{u}) := Test (toDiscπ₀ X.s)

lemma natural {X Y : Space.{u}} (f : X ⟶ Y) :
    Weak.hom f ≫ toDiscπ₀ Y.s =
      toDiscπ₀ X.s ≫ Weak.hom (discrete.map (components.map f)) := by
  ext n x
  exact congrArg (π₀.mk (X := Y.s)) ((Weak.hom f).naturality_apply
    (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm

lemma isSet_iff {X Y : Space.{u}} (f : X ⟶ Y) : IsSetSpace X ↔ IsSetSpace Y := by
  unfold IsSetSpace Test
  apply forall_congr'
  intro W
  apply forall_congr'
  intro h
  erw [← Function.Bijective.of_comp_iff (mapπ₀ ((MonoidalClosed.pre (toDiscπ₀ X.s)).app W)) (Weak.test (discrete.map (components.map f)) W),
    ← pre_comp, ← natural f, pre_comp, Function.Bijective.of_comp_iff' (Weak.test f W)]
  rfl

def collapse {X : Space.{u}} (h : IsSetSpace X) : X ⟶ discrete.obj (components.obj X) :=
  show Weak X _ from ⟨toDiscπ₀ X.s, components_of_test _ h, h⟩

abbrev ZG := FreeGroupoid Space.{u}
abbrev inc := FreeGroupoid.of Space.{u}
abbrev proj := FreeGroupoid.lift components.{u}
abbrev back := discrete.{u} ⋙ inc

def Good (x : ZG.{u}) := IsSetSpace x.as.as
def eta {x : ZG.{u}} (h : Good x) : x ⟶ back.obj (proj.obj x) :=
  inc.map (collapse (X := x.as.as) h)

theorem zigzag {x y : ZG.{u}} (f : x ⟶ y) :
    (Good x ↔ Good y) ∧ ∀ (hx : Good x) (hy : Good y),
      f ≫ eta hy = eta hx ≫ back.map (proj.map f) := by
  induction f using FreeGroupoid.hom_rec with
  | homMk f =>
    refine ⟨isSet_iff f, fun hx hy => ?_⟩
    rw [FreeGroupoid.lift_map_homMk]
    have e := congrArg inc.map (Weak.ext (natural f) :
      f ≫ collapse hy = collapse hx ≫ discrete.map (components.map f))
    erw [Functor.map_comp, Functor.map_comp] at e
    exact e
  | inv f ih =>
    refine ⟨ih.1.symm, fun hx hy => ?_⟩
    rw [Functor.map_inv, Functor.map_inv, ← cancel_epi f, IsIso.hom_inv_id_assoc,
      ← Category.assoc, ih.2 hy hx, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  | comp f g ih jh =>
    refine ⟨ih.1.trans jh.1, fun hx hz => ?_⟩
    have hy := ih.1.mp hx
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, jh.2 hy hz,
      ← Category.assoc, ih.2 hx hy, Category.assoc]

def discretePi (T : Type u) : T ≃ π₀ (disc T) :=
  Equiv.ofBijective (fun t => π₀.mk (X := disc T) t)
    ⟨fun _ _ e => disc_eq_of_π₀_eq e, π₀.mk_surjective⟩

lemma good_discrete (T : Core (Type u)) : Good (back.obj T) := by
  let e := discretePi T.of
  let w : Weak ⟨disc T.of⟩ ⟨disc (π₀ (disc T.of))⟩ := weakIso (discMap e) (discMap e.symm)
    (by ext n x; exact e.symm_apply_apply x)
    (by ext n x; exact e.apply_symm_apply x)
  exact w.test

lemma zigzag_injective {x y : ZG.{u}} (hx : Good x) (hy : Good y) :
    Function.Injective (fun f : x ⟶ y => proj.map f) := by
  intro f g h
  apply (cancel_mono (eta hy)).mp
  rw [(zigzag f).2 hx hy, (zigzag g).2 hx hy]
  exact congrArg (fun k => eta hx ≫ back.map k) h

lemma back_injective {T U : Core (Type u)} :
    Function.Injective (fun f : T ⟶ U => back.map f) := by
  intro f g h
  have a := congrArg (fun k => proj.map k) h
  change proj.map (FreeGroupoid.homMk (discrete.map f)) =
    proj.map (FreeGroupoid.homMk (discrete.map g)) at a
  rw [FreeGroupoid.lift_map_homMk, FreeGroupoid.lift_map_homMk] at a
  exact (discrete ⋙ components).map_injective a


theorem back_bijective (T U : Core (Type u)) :
    Function.Bijective (fun f : T ⟶ U => back.map f) := by
  refine ⟨back_injective, ?_⟩
  intro k
  let e : π₀ (disc T.of) ≃ π₀ (disc U.of) := (proj.map k).iso.toEquiv
  let f : T ⟶ U := ⟨((discretePi T.of).trans (e.trans (discretePi U.of).symm)).toIso⟩
  refine ⟨f, zigzag_injective (good_discrete T) (good_discrete U) ?_⟩
  change proj.map (FreeGroupoid.homMk (discrete.map f)) = proj.map k
  rw [FreeGroupoid.lift_map_homMk]
  apply Core.hom_ext
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨t,rfl⟩ := (discretePi T.of).surjective a
  exact (discretePi U.of).apply_symm_apply (e (discretePi T.of t))

def permArrow (T : Type u) (e : Equiv.Perm T) :
    (⟨T⟩ : Core (Type u)) ⟶ (⟨T⟩ : Core (Type u)) := ⟨e.toIso⟩

/-- Automorphisms in the groupoid completion of *all* weak maps of spaces,
including zigzags passing through nondiscrete simplicial sets. -/
def permLoops (T : Type u) : Equiv.Perm T ≃* CategoryTheory.End (back.obj ⟨T⟩) where
  toFun e := CategoryTheory.End.of (back.map (permArrow T e))
  invFun k := ((Equiv.ofBijective _ (back_bijective ⟨T⟩ ⟨T⟩)).symm k.asHom).iso.toEquiv
  left_inv e := by
    have h := (Equiv.ofBijective _ (back_bijective ⟨T⟩ ⟨T⟩)).symm_apply_apply (permArrow T e)
    exact congrArg (fun a => a.iso.toEquiv) h
  right_inv k := by
    apply CategoryTheory.End.homEquiv.injective
    exact (Equiv.ofBijective _ (back_bijective ⟨T⟩ ⟨T⟩)).apply_symm_apply k.asHom
  map_mul' e f := by
    apply CategoryTheory.End.homEquiv.injective
    change back.map (permArrow T (e * f)) = back.map (permArrow T f) ≫ back.map (permArrow T e)
    rw [← Functor.map_comp]
    rfl

end
end NaturalCoherence.SpaceWeakMaps
