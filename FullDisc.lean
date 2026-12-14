module

public import Localized

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.Localized
open SpaceWeakMaps
noncomputable section
universe u v w
def D : Type u ⥤ SSet.{u} where
  obj T := disc T
  map f := discMap f
  map_id _ := rfl
  map_comp _ _ := rfl

def project : 𝟭 SSet.{u} ⟶ pi ⋙ D where
  app X := toDiscπ₀ X
  naturality X Y f := by
    ext n x
    exact congrArg (π₀.mk (X := Y)) (f.naturality_apply
      (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm

variable {C : Type w} [Category.{v} C] (L : SSet.{u} ⥤ C) [L.IsLocalization weak]
abbrev P := Localization.lift pi inverts L
def θ : L ⟶ L ⋙ (P L ⋙ D ⋙ L) :=
  CategoryTheory.Functor.whiskerRight project L ≫
    CategoryTheory.Functor.whiskerRight (Localization.fac pi inverts L).inv (D ⋙ L)
def liftθ : 𝟭 C ⟶ P L ⋙ D ⋙ L :=
  (Localization.fullyFaithfulWhiskeringLeft L weak C).preimage (θ L)

def e (T : Type u) : T ≅ (P L).obj (L.obj (D.obj T)) :=
  (discretePi T).toIso ≪≫ (Localization.fac pi inverts L).symm.app (D.obj T)

lemma formula (T : Type u) : (liftθ L).app (L.obj (D.obj T)) =
    (D ⋙ L).map (e L T).hom := by
  have eq := (Localization.fullyFaithfulWhiskeringLeft L weak C).map_preimage
    (X := 𝟭 C) (Y := P L ⋙ D ⋙ L) (θ L)
  unfold e
  erw [Iso.trans_hom,Functor.map_comp]
  exact NatTrans.congr_app eq (D.obj T)

lemma onto {T U : Type u} (f : (D ⋙ L).obj T ⟶ (D ⋙ L).obj U) :
    ∃ g : T ⟶ U, (D ⋙ L).map g = f := by
  refine ⟨(e L T).hom ≫ (P L).map f ≫ (e L U).inv,?_⟩
  have h := (liftθ L).naturality f
  change f ≫ (liftθ L).app (L.obj (D.obj U)) =
    (liftθ L).app (L.obj (D.obj T)) ≫ (D ⋙ L).map ((P L).map f) at h
  rw [formula,formula] at h
  rw [Functor.map_comp,Functor.map_comp,← Category.assoc,← h,Category.assoc,
    ← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.comp_id]
end
end NaturalCoherence.Localized

