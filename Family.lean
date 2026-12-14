module

public import Index

@[expose] public section

open CategoryTheory SSet Simplicial Limits
namespace NaturalCoherence.Indexed
open SpaceWeakMaps
noncomputable section
universe u
structure Family (X : SSet.{u}) where
  F : Shape X ⥤ SSet.{u}
  respects : ∀ {i j} (f : i ⟶ j), Last (X := X) f → Test (F.map f)
variable {X : SSet.{u}}
instance : Category (Family X) where
  Hom A B := {η : A.F ⟶ B.F // ∀ i, Test (η.app i)}
  id A := ⟨𝟙 _,fun i => Weak.test (𝟙 (⟨A.F.obj i⟩ : Space))⟩
  comp η θ := ⟨η.val ≫ θ.val, by
    intro i W h
    rw [NatTrans.comp_app,pre_comp]
    exact (η.property i W).comp (θ.property i W)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

def read (i : Shape X) : Family X ⥤ Space.{u} where
  obj A := ⟨A.F.obj i⟩
  map η := ⟨η.val.app i,components_of_test _ (η.property i),η.property i⟩
  map_id _ := Weak.ext rfl
  map_comp _ _ := Weak.ext rfl
def constant (X : SSet.{u}) : Space.{u} ⥤ Family X where
  obj A := ⟨(CategoryTheory.Functor.const _).obj A.s, fun _ _ => Weak.test (𝟙 A)⟩
  map f := ⟨(CategoryTheory.Functor.const _).map (Weak.hom f), fun _ => Weak.test f⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def collapse (c : Contract X) : 𝟭 (Family X) ⟶ read c.t ⋙ constant X where
  app A := ⟨{
    app i := A.F.map (c.endpt.from i)
    naturality i j f := by
      change A.F.map f ≫ A.F.map _ = A.F.map _ ≫ 𝟙 _
      rw [Category.comp_id,← Functor.map_comp,c.endpt.hom_ext (f ≫ _) (c.endpt.from i)] },
    fun i => A.respects _ (c.last i)⟩
  naturality A B f := by
    apply Subtype.ext
    apply NatTrans.ext; funext i
    exact (f.val.naturality (c.endpt.from i)).symm

abbrev hom (C D : SSet.{u}) :=
  (free (nerve (Family (Limits.prod C D.op)))).X
end
end NaturalCoherence.Indexed

