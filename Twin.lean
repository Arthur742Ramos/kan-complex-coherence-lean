module

public import Family
public import Higher

@[expose] public section

open CategoryTheory SSet Simplicial Limits MonoidalClosed
namespace NaturalCoherence.Indexed
open SpaceWeakMaps SpaceWeakMaps.Covariant PiTransfer HomotopyDiagonal
noncomputable section
universe u
abbrev c := singleton terminalBase.{u}
abbrev A := hom star.{u} star.{u}
abbrev B := profunctorHom star.{u} star.{u}
def ev : A.{u} ⟶ Z.{u} := send (nerveMap (read c.t))
def coev : Z.{u} ⟶ A.{u} := send (nerveMap (constant _))
variable {X Y : SSet.{u}}


def undoRev (f : X ⟶ Y) (g : Y ⟶ X) (H : SSet.Homotopy (𝟙 X) (f ≫ g)) :
    SSet.Homotopy (send f ≫ send g) (𝟙 _) := by
  have h : π₀.mk (vtx (send f ≫ send g)) = π₀.mk (vtx (𝟙 (free X).X)) := by
    apply mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne (unit X) (unit_anodyne X))
    have e := congrArg (mapπ₀ ((ihom X).map (unit X))) (π₀_eq_of_homotopy H)
    simp only [mapπ₀_mk,ihom_map_vtx, Category.id_comp, Category.assoc] at e
    simp only [mapπ₀_mk,pre_app_vtx,Category.comp_id,← Category.assoc,send_unit]
    rw [Category.assoc,send_unit]
    exact e.symm
  exact homotopyOfEdge (Classical.choice (nonempty_edge_of_π₀_eq h))


def dep : SSet.Homotopy (ev.{u} ≫ coev) (𝟙 _) := by
  exact undoRev _ _ (nerveSlide (collapse c.{u}))
def indep : SSet.Homotopy (coev.{u} ≫ ev) (𝟙 _) :=
  undo _ _ (nerveSlide (𝟙 (𝟭 Space.{u})))
def toCov : A.{u} ⟶ B.{u} := ev ≫ pointIso.inv
def fromCov : B.{u} ⟶ A.{u} := pointIso.hom ≫ coev
def back : SSet.Homotopy (toCov.{u} ≫ fromCov) (𝟙 _) := by
  unfold toCov fromCov
  rw [Category.assoc,pointIso.inv_hom_id_assoc]
  exact dep
def forth : SSet.Homotopy (fromCov.{u} ≫ toCov) (𝟙 _) := by
  have e := congrArg (mapπ₀ ((MonoidalClosed.pre pointIso.{u}.hom).app Z))
    (π₀_eq_of_homotopy indep)
  have h := congrArg (mapπ₀ ((ihom B).map pointIso.inv)) e
  simp only [mapπ₀_mk,pre_app_vtx,ihom_map_vtx,Category.comp_id,pointIso.hom_inv_id,
    Category.assoc] at h
  unfold fromCov toCov
  rw [Category.assoc]
  exact homotopyOfEdge (Classical.choice (nonempty_edge_of_π₀_eq h))
end
end NaturalCoherence.Indexed

