module

public import FullDisc

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.Localized
open SpaceWeakMaps
noncomputable section
universe u v w
variable {C : Type w} [Category.{v} C] (L : SSet.{u} ⥤ C) [L.IsLocalization weak]
lemma detects {T U : Type u} (f g : T ⟶ U)
    (h : (D ⋙ L).map f = (D ⋙ L).map g) : f = g := by
  let a := Localization.fac pi inverts L
  have eq : pi.map (D.map f) = pi.map (D.map g) := by
    rw [← cancel_epi (a.hom.app (D.obj T)),← a.hom.naturality,← a.hom.naturality]
    change L.map (D.map f) = L.map (D.map g) at h
    simp only [Functor.comp_map,h]
  apply ConcreteCategory.hom_ext
  intro x
  exact disc_eq_of_π₀_eq (ConcreteCategory.congr_hom eq (π₀.mk (X := disc T) x))

def fullyFaithful : (D ⋙ L).FullyFaithful := by
  letI : (D ⋙ L).Full := ⟨fun f => onto L f⟩
  letI : (D ⋙ L).Faithful := ⟨fun {X Y f g} h => detects L f g h⟩
  exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

def symmetry (T : Type u) : Equiv.Perm T ≃* CategoryTheory.Aut T where
  toFun e := CategoryTheory.Aut.of e.toIso
  invFun e := e.asIso.toEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def group : CategoryTheory.Aut (L.obj (disc (ULift.{u} Bool))) ≃* Multiplicative (ZMod 2) :=
  (((fullyFaithful L).autMulEquivOfFullyFaithful (ULift.{u} Bool)).symm.trans
    (symmetry _).symm).trans pairGroup
end
end NaturalCoherence.Localized

