module

public import Select

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalClosed MonoidalCategory
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal
noncomputable section
universe u
def classifyS : Selected.{u} ⟶ N.{u} := incS ≫ proj
def exhibitS : N.{u} ⟶ Selected.{u} := sectionMap ≫ retS

def classify_after : SSet.Homotopy (𝟙 N.{u}) (exhibitS ≫ classifyS) := by
  unfold classifyS exhibitS
  rw [Category.assoc,← Category.assoc retS, splitS,← Category.assoc,section_fixed]
  exact sectionProj

def exhibit_after : SSet.Homotopy (𝟙 Selected.{u}) (classifyS ≫ exhibitS) := by
  let H := homotopyOfEdge (Classical.choice
    (nonempty_edge_of_π₀_eq (compress pair.{u} pairGood)))
  refine mkHomotopy ((incS ▷ Δ[1]) ≫ H.h ≫ retS) ?_ ?_
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,H.h₀,← Category.assoc,inc_fixed,ret_id]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,H.h₁,← Category.assoc,← Category.assoc,inc_fixed]
    simp only [classifyS,exhibitS,Category.assoc]
end
end NaturalCoherence.PiTransfer

