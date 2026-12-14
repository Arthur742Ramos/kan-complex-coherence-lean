module

public import Localized

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.Localized
open SpaceWeakMaps PresheafKleisli QuasiCore PresheafEvaluation SSet.HomotopyCategory
noncomputable section
universe u
variable {Q : SSet.{u+1}} (q : nerve SSet.{u} ⟶ Q)
abbrev H (Q : SSet.{u+1}) := homSpace Δ[0] Δ[0] Q

def coreD : nerve DiscSpaces.{u} ⟶ (core (nerve DiscSpaces.{u}) : SSet.{u+1}) where
  app n := ↾fun x => ⟨x, fun _ => SpaceWeakMaps.invertible (Edge.mk' _)⟩
  naturality := by intros; ext x; rfl

def incl : nerve DiscSpaces.{u} ⟶ H Q :=
  coreD ≫ mapCore (nerveMap d ≫ q) ≫ (atPoint Q).inv
def forget (Q : SSet.{u+1}) : H Q ⟶ Q := (atPoint Q).hom ≫ (core Q).ι
lemma composite : incl q ≫ forget Q = nerveMap d ≫ q := by
  unfold incl forget
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rfl

lemma mapped {T U : DiscSpaces.{u}} (f : T ⟶ U) :
    ((nerve.edgeMk f).map (nerveMap d ≫ q)) = (nerve.edgeMk (d.map f)).map q := by
  have e : (nerve.edgeMk f).map (nerveMap d) = nerve.edgeMk (d.map f) := by
    apply nerve.homEquiv.injective
    exact (nerve.homEquiv_edgeMk_map_nerveMap f d).trans (nerve.homEquiv_edgeMk (d.map f)).symm
  exact congrArg (fun l => SSet.Edge.map l q) e

lemma parallel {Y : SSet.{u+1}} (i : nerve DiscSpaces.{u} ⟶ Y) (r : Y ⟶ Q)
    (hy : EmptyOrContractible Y) :
    homMk ((nerve.edgeMk (𝟙 two)).map (i ≫ r)) =
    homMk ((nerve.edgeMk swapTwo).map (i ≫ r)) := by
  rcases hy with he | hc
  · exact (he.false (i.app _ twoV)).elim
  obtain ⟨c⟩ := exists_compStruct_id hc ((nerve.edgeMk (𝟙 two)).map i)
    ((nerve.edgeMk swapTwo).map i)
  have t := c.map r
  rw [Edge.map_id] at t
  have eq := homMk_comp_homMk t
  erw [homMk_id,Category.comp_id] at eq
  exact eq

theorem obstruction [(induced q).IsLocalization weak] :
    ¬ EmptyOrContractible (H Q) := by
  intro h
  have eq := parallel (incl q) (forget Q) h
  rw [composite,mapped,mapped] at eq
  exact swapTwo_ne_id (faithful q _ _ eq).symm
end
end NaturalCoherence.Localized

