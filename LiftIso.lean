module

public import Cylinder

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalClosed
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal SpaceWeakMaps SpaceWeakMaps.Covariant
noncomputable section
universe u v
variable {X Y : SSet.{u}}
def send (f : X ⟶ Y) := (lift (free Y) (f ≫ unit Y)).hom
lemma send_unit (f : X ⟶ Y) : unit X ≫ send f = f ≫ unit Y := unit_lift _ _

def undo (f : X ⟶ Y) (g : Y ⟶ X) (H : SSet.Homotopy (f ≫ g) (𝟙 X)) :
    SSet.Homotopy (send f ≫ send g) (𝟙 _) := by
  have h : π₀.mk (vtx (send f ≫ send g)) = π₀.mk (vtx (𝟙 (free X).X)) := by
    apply mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne (unit X) (unit_anodyne X))
    have e := congrArg (mapπ₀ ((ihom X).map (unit X))) (π₀_eq_of_homotopy H)
    simp only [mapπ₀_mk,ihom_map_vtx, Category.id_comp, Category.assoc] at e
    simp only [mapπ₀_mk,pre_app_vtx,Category.comp_id,← Category.assoc,send_unit]
    rw [Category.assoc,send_unit]
    exact e
  exact homotopyOfEdge (Classical.choice (nonempty_edge_of_π₀_eq h))

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
def retract (e : C ≌ D) : SSet.Homotopy
    (send (nerveMap e.functor) ≫ send (nerveMap e.inverse)) (𝟙 _) :=
  undo _ _ (nerveSlide e.unitIso.inv)

theorem diagramComparison : ∃ (f : profunctorHom star.{u} star.{u} ⟶ pointHom.{u})
    (g : pointHom.{u} ⟶ profunctorHom star.{u} star.{u}),
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 _)) :=
  ⟨_,_,⟨retract atPoint⟩,⟨retract atPoint.symm⟩⟩
end
end NaturalCoherence.PiTransfer

