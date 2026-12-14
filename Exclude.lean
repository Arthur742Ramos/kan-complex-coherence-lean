module

public import Self
public import NaturalCoherence.WeakContractible

@[expose] public section

open CategoryTheory Limits SSet Simplicial Opposite
namespace NaturalCoherence.Actual
open QuasiCore SpaceWeakMaps PresheafKleisli
noncomputable section
universe u v
lemma connected {W : SSet.{v}} (h : IsContractibleKan W) : Subsingleton (π₀ W) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := π₀.mk_surjective a
  obtain ⟨y,rfl⟩ := π₀.mk_surjective b
  obtain ⟨e⟩ := nonempty_edge_of_rlp (terminal.from W) h (e₀ := x) (e₁ := y)
    (Edge.ofEq (Edge.id _) rfl (by apply SSet.yonedaEquiv.symm.injective; apply terminalIsTerminal.hom_ext))
  exact π₀.sound e

abbrev two := ULift.{u} Bool
theorem exclude {W : SSet.{u+1}} (f : Ω two.{u} ⟶ W)
    (hf : Function.Injective (mapπ₀ f)) : ¬ EmptyOrContractible W := by
  rintro (he|hc)
  · exact he.false (f.app _ (point (1 : Equiv.Perm two.{u})))
  have := connected hc
  apply swapTwo_ne_id.{u}
  apply autTwoEquiv.injective
  apply (labels two.{u}).injective
  apply hf
  exact Subsingleton.elim _ _

theorem noMaps : ¬ EmptyOrContractibleMaps kl.{u} := by
  intro h
  exact exclude (𝟙 (Ω two.{u})) (by intro x y e; simpa only [mapπ₀_id_apply] using e)
    (h (marked two.{u}) (marked two.{u}))

theorem noCore {H : SSet.{u+1}} (h : EmptyOrContractibleMaps H) :
    IsEmpty (kl.{u} ≅ (core H : SSet)) := by
  constructor
  intro i
  let d := move i (marked two.{u})
  exact exclude d.hom (π₀Functor.mapIso d).toEquiv.injective
    (core_emptyOrContractibleMaps h (i.hom.app _ (marked two.{u})) (i.hom.app _ (marked two.{u})))
end
end NaturalCoherence.Actual
