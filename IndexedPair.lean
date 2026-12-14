module

public import Twin

@[expose] public section

open CategoryTheory SSet Simplicial Limits MonoidalClosed
namespace NaturalCoherence.Indexed
open SpaceWeakMaps SpaceWeakMaps.Covariant PiTransfer HomotopyDiagonal PresheafKleisli QuasiCore
noncomputable section
universe u
def embedSet : PiTransfer.N.{u} ⟶ A.{u} := nerveMap (discrete ⋙ constant _) ≫ unit _
def detect : A.{u} ⟶ PiTransfer.N.{u} := ev ≫ proj
theorem preserves : embedSet.{u} ≫ toCov = Covariant.insert := by
  unfold embedSet toCov ev
  rw [Category.assoc,← Category.assoc (unit _),send_unit]
  rw [Category.assoc (nerveMap (read c.t))]
  rw [show unit W ≫ pointIso.{u}.inv = nerveMap (overPoint terminalBase) ≫ unit _ from
    send_unit (nerveMap (overPoint terminalBase))]
  rfl

theorem compare : embedSet.{u} ≫ detect = nerveMap (discrete.{u} ⋙ components) := by
  unfold embedSet detect ev
  rw [Category.assoc,← Category.assoc (unit _),send_unit,Category.assoc,proj_spec]
  rfl

theorem obstruction :
    ¬ EmptyOrContractible (A.{u}) := by
  apply not_emptyOrContractible_of_detect detect
    ((nerve.edgeMk (𝟙 two.{u})).map embedSet) ((nerve.edgeMk swapTwo.{u}).map embedSet)
  intro h
  let G := discrete.{u} ⋙ components
  have h1 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp embedSet detect G
    compare (𝟙 two.{u})
  have h2 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp embedSet detect G
    compare swapTwo.{u}
  have h3 : HEq (G.map (𝟙 two.{u})) (G.map swapTwo.{u}) := h1.symm.trans ((heq_of_eq h).trans h2)
  exact swapTwo_ne_id (G.map_injective (eq_of_heq h3)).symm
end
end NaturalCoherence.Indexed

