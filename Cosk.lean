module

public import Slice

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.PiTransfer
noncomputable section
universe u v
lemma low (n : ℕ) : IsIso ((truncation 2).map (∂Δ[n+3] : SSet.Subcomplex (Δ[n+3] : SSet.{u})).ι) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro k
  rw [isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun x => ⟨⟨x,?_⟩,rfl⟩⟩
  intro h
  have hc := Fintype.card_le_of_surjective _ h
  change Fintype.card (Fin (n+3+1)) ≤ Fintype.card (Fin (k.unop.obj.len+1)) at hc
  simp only [Fintype.card_fin] at hc
  have := k.unop.property
  omega

theorem nerveExtend {C : Type u} [Category.{v} C] {n : ℕ}
    (b : (∂Δ[n+3] : SSet) ⟶ nerve C) : ∃ g : Δ[n+3] ⟶ nerve C, (∂Δ[n+3]).ι ≫ g = b := by
  let e := (nerve C).isoCoskOfIsCoskeletal 2
  let L := SimplicialObject.coskAdj (C := Type (max u v)) 2
  let Y := (truncation 2).obj (nerve C)
  let i := (∂Δ[n+3] : SSet.Subcomplex (Δ[n+3] : SSet.{max u v})).ι
  letI : IsIso ((truncation 2).map i) := low n
  let h := (L.homEquiv _ Y).symm (b ≫ e.hom)
  refine ⟨L.homEquiv _ Y (inv ((truncation 2).map i) ≫ h) ≫ e.inv, ?_⟩
  change i ≫ _ ≫ e.inv = b
  rw [← Category.assoc,← L.homEquiv_naturality_left,IsIso.hom_inv_id_assoc]
  unfold h
  rw [Equiv.apply_symm_apply,Category.assoc,e.hom_inv_id,Category.comp_id]
end
end NaturalCoherence.PiTransfer

