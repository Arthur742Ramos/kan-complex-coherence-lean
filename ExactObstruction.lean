module

public import ExactGroup

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.CorePi
open QuasiCore SSet.FundamentalGroupoid PresheafEvaluation Localized PresheafKleisli
noncomputable section
universe u
variable {Q : SSet.{u+1}} [Q.Quasicategory] (L : SSet.{u} ⥤ Ho Q)
lemma collapses (hc : IsContractibleKan (H Q)) (x : (V Q) _⦋0⦌) :
    Subsingleton (CategoryTheory.End (SSet.FundamentalGroupoid.mk x)) := by
  constructor
  intro f g
  apply CategoryTheory.End.homEquiv.injective
  obtain ⟨a,ha⟩ := represent (CategoryTheory.End.homEquiv f)
  obtain ⟨b,hb⟩ := represent (CategoryTheory.End.homEquiv g)
  rw [ha,hb]
  let i := atPoint Q
  obtain ⟨t⟩ := exists_compStruct_id hc (a.map i.inv) (b.map i.inv)
  have t' := t.map i.hom
  rw [Edge.map_id] at t'
  have eq := t'.homMk_comp
  erw [homMk_id,Category.comp_id] at eq
  change homMk (a.map (i.inv ≫ i.hom)) = homMk (b.map (i.inv ≫ i.hom)) at eq
  rw [i.inv_hom_id] at eq
  exact eq
include L in
theorem exactObstruction [L.IsLocalization weak] : ¬ EmptyOrContractible (H Q) := by
  rintro (he|hc)
  · exact he.false (mark L)
  let e := (loopAut (point L)).trans (Localized.group L)
  haveI := collapses hc (point L)
  have h : Subsingleton (Multiplicative (ZMod 2)) := e.surjective.subsingleton
  exact zero_ne_one (show (0 : ZMod 2) = 1 from congrArg Multiplicative.toAdd
    (h.elim (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)))
end
end NaturalCoherence.CorePi

