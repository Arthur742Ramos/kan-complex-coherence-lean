module

public import NaturalCoherence.QuasiCore
public import NaturalCoherence.BasedSubcomplex

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
namespace NaturalCoherence.LeftMap
open QuasiCore Based
noncomputable section
variable {X Y : SSet.{0}} {a b : X _⦋0⦌} {c d : Y _⦋0⦌}

def map (f : X ⟶ Y) (u : f.app _ a = c) (v : f.app _ b = d) :
    LMap X a b ⟶ LMap Y c d where
  app m := ↾fun z => ⟨f.app _ z.val, by
    obtain ⟨l,r⟩ := z.property
    constructor
    · change Y.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len+1⦌ 0).op (f.app _ z.val) = c
      erw [← NatTrans.naturality_apply, l,u]
    · change Y.map (SimplexCategory.δ (n := m.unop.len) 0).op (f.app _ z.val) =
        Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op d
      erw [← NatTrans.naturality_apply,r,NatTrans.naturality_apply,v]⟩
  naturality j k g := by ext s; apply Subtype.ext; exact NatTrans.naturality_apply f (shiftHom g.unop).op s.val

def iso (f : X ≅ Y) (u : f.hom.app _ a = c) (v : f.hom.app _ b = d) :
    LMap X a b ≅ LMap Y c d where
  hom := map f.hom u v
  inv := map f.inv (by subst c; exact (f.app _).hom_inv_id_apply a)
    (by subst d; exact (f.app _).hom_inv_id_apply b)
  hom_inv_id := by ext j s; apply Subtype.ext; exact (f.app _).hom_inv_id_apply s.val
  inv_hom_id := by ext j s; apply Subtype.ext; exact (f.app _).inv_hom_id_apply s.val

theorem allVertices {n : ℕ} (s : (LMap X a a) _⦋n⦌) :
    s.val ∈ (basedSubcomplex a).obj (op ⦋n+1⦌) := by
  intro i
  cases i using Fin.cases with
  | zero => exact s.property.1
  | succ i =>
    have e : SimplexCategory.const ⦋0⦌ ⦋n+1⦌ i.succ =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ SimplexCategory.δ 0 := rfl
    have h : SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = 𝟙 _ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact @Subsingleton.elim (Fin 1) inferInstance _ _
    erw [e,op_comp,Functor.map_comp_apply,s.property.2,← Functor.map_comp_apply,← op_comp,h,op_id,
      Functor.map_id_apply]

def basedIso (a : X _⦋0⦌) :
    LMap (basedSubcomplex a : SSet.{0}) (basePt a) (basePt a) ≅ LMap X a a where
  hom := map (basedSubcomplex a).ι rfl rfl
  inv :=
    { app := fun m => ↾fun s =>
        ⟨⟨s.val,allVertices (n := m.unop.len) s⟩,Subtype.ext s.property.1,Subtype.ext s.property.2⟩
      naturality := fun _ _ _ => by ext; rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl
end
end NaturalCoherence.LeftMap
