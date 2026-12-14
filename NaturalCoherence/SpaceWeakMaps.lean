module

public import NaturalCoherence.FixedDim
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.PUnit

@[expose] public section


/-! The weak-map category for the classification space of spaces.
We use simplicial sets as a presentation of spaces. Maps are tested on
components and by precomposition into every Kan target. In particular,
this category includes noninvertible weak equivalences. -/

open CategoryTheory Simplicial SSet Opposite
universe u
namespace NaturalCoherence.SpaceWeakMaps
noncomputable section

structure Space where
  s : SSet.{u}

structure Weak (X Y : Space.{u}) where
  hom : X.s ⟶ Y.s
  components : Function.Bijective (mapπ₀ hom)
  test : ∀ (Z : SSet.{u}) [KanComplex Z],
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre hom).app Z))

@[ext] lemma Weak.ext {X Y : Space.{u}} {f g : Weak X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

lemma comp_bij {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Function.Bijective (mapπ₀ f)) (hg : Function.Bijective (mapπ₀ g)) :
    Function.Bijective (mapπ₀ (f ≫ g)) := by
  rw [show mapπ₀ (f ≫ g) = mapπ₀ g ∘ mapπ₀ f from funext (mapπ₀_comp_apply f g)]
  exact hg.comp hf

lemma id_bij (X : SSet.{u}) : Function.Bijective (mapπ₀ (𝟙 X)) := by
  rw [show mapπ₀ (𝟙 X) = id from funext (fun x => mapπ₀_id_apply x)]
  exact Function.bijective_id

instance : Category Space.{u} where
  Hom := Weak
  id X := ⟨𝟙 X.s, id_bij _, fun Z _ => by
    rw [MonoidalClosed.pre_id, NatTrans.id_app]
    exact id_bij _⟩
  comp f g := ⟨f.hom ≫ g.hom, comp_bij f.components g.components, fun Z _ => by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
    exact comp_bij (g.test Z) (f.test Z)⟩
  id_comp f := Weak.ext (Category.id_comp _)
  comp_id f := Weak.ext (Category.comp_id _)
  assoc f g h := Weak.ext (Category.assoc _ _ _)

def components : Space.{u} ⥤ Core (Type u) where
  obj X := ⟨π₀ X.s⟩
  map f := ⟨(Equiv.ofBijective (mapπ₀ (Weak.hom f)) (Weak.components f)).toIso⟩
  map_id X := by
    apply Core.hom_ext
    exact ConcreteCategory.hom_ext _ _ (fun x => mapπ₀_id_apply x)
  map_comp f g := by
    apply Core.hom_ext
    exact ConcreteCategory.hom_ext _ _ (fun x => mapπ₀_comp_apply (Weak.hom f) (Weak.hom g) x)

lemma bij_of_inverse {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g = 𝟙 _) (k : g ≫ f = 𝟙 _) : Function.Bijective (mapπ₀ f) := by
  have a : Function.LeftInverse (mapπ₀ g) (mapπ₀ f) := fun x => by
    rw [← mapπ₀_comp_apply, h, mapπ₀_id_apply]
  have b : Function.RightInverse (mapπ₀ g) (mapπ₀ f) := fun x => by
    rw [← mapπ₀_comp_apply, k, mapπ₀_id_apply]
  exact ⟨a.injective, b.surjective⟩

def weakIso {X Y : Space.{u}} (f : X.s ⟶ Y.s) (g : Y.s ⟶ X.s)
    (h : f ≫ g = 𝟙 _) (k : g ≫ f = 𝟙 _) : Weak X Y where
  hom := f
  components := bij_of_inverse f g h k
  test Z _ := bij_of_inverse _ ((MonoidalClosed.pre g).app Z)
    (by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, k, MonoidalClosed.pre_id]; rfl)
    (by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, h, MonoidalClosed.pre_id]; rfl)

def discrete : Core (Type u) ⥤ Space.{u} where
  obj A := ⟨disc A.of⟩
  map f := weakIso (discMap f.iso.hom) (discMap f.iso.inv)
    (by ext n x; exact ConcreteCategory.congr_hom f.iso.hom_inv_id x)
    (by ext n x; exact ConcreteCategory.congr_hom f.iso.inv_hom_id x)
  map_id _ := Weak.ext rfl
  map_comp _ _ := Weak.ext rfl

instance discrete_components_faithful : (discrete.{u} ⋙ components).Faithful where
  map_injective {A B} f g h := by
    apply Core.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    have h' := congrArg (fun k => k.iso.hom (π₀.mk (X := disc A.of) x)) h
    exact disc_eq_of_π₀_eq (T := B.of) (t := f.iso.hom x) (t' := g.iso.hom x) h'

abbrev Pt := Discrete PUnit.{1}
abbrev Diagrams := Pt ⥤ Ptᵒᵖ ⥤ Space.{u}

/-- Evaluation of space-valued functors on the point, including all weak
natural transformations, with the presheaf variable contravariant. -/
def pointEvaluation : Diagrams.{u} ≌ Space.{u} :=
  (Functor.equiv (C := Ptᵒᵖ ⥤ Space.{u})).trans
    ((Discrete.opposite PUnit.{1}).congrLeft.trans (Functor.equiv (C := Space.{u})))

def includeDiscrete : Core (Type u) ⥤ Diagrams.{u} :=
  discrete ⋙ pointEvaluation.inverse

def projectComponents : Diagrams.{u} ⥤ Core (Type u) :=
  pointEvaluation.functor ⋙ components

instance point_faithful : (includeDiscrete.{u} ⋙ projectComponents).Faithful :=
  inferInstanceAs (discrete.{u} ⋙ components).Faithful

end
end NaturalCoherence.SpaceWeakMaps

