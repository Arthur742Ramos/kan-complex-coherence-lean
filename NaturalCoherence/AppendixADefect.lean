module

public import Mathlib.CategoryTheory.Bicategory.Basic

@[expose] public section


/-! The labelled tetrahedron defect calculation in an arbitrary bicategory. -/
open CategoryTheory Bicategory
namespace NaturalCoherence.AppendixA
universe u v w
variable {B : Type u} [Bicategory.{w,v} B] {a b c d : B}
variable {x X : a ⟶ b} {y Y : b ⟶ c} {z Z : c ⟶ d}
  {p P : a ⟶ c} {q Q : b ⟶ d} {r R : a ⟶ d}

def faceDefect (s : p ≅ x ≫ y) (i : x ≅ X) (j : y ≅ Y) (l : p ≅ P)
    (t : X ≫ Y ⟶ P) : p ⟶ p :=
  s.hom ≫ i.hom ▷ y ≫ X ◁ j.hom ≫ t ≫ l.inv

def hatLeft (s : r ≅ p ≫ z) (f : p ⟶ p) : r ⟶ r :=
  s.hom ≫ f ▷ z ≫ s.inv

def hatRight (s : r ≅ x ≫ q) (f : q ⟶ q) : r ⟶ r :=
  s.hom ≫ x ◁ f ≫ s.inv

theorem faceDefect_equation
    (i : x ≅ X) (j : y ≅ Y) (k : z ≅ Z) (l : p ≅ P) (m : q ≅ Q) (n : r ≅ R)
    (s : p ≅ x ≫ y) (t : q ≅ y ≫ z) (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (A : X ≫ Y ⟶ P) (D : Y ≫ Z ⟶ Q) (C : P ≫ Z ⟶ R) (E : X ≫ Q ⟶ R)
    (schedule : s.inv ▷ z ≫ u.inv = (α_ x y z).hom ≫ x ◁ t.inv ≫ v.inv)
    (tet : A ▷ Z ≫ C = (α_ X Y Z).hom ≫ X ◁ D ≫ E) :
    hatLeft u (faceDefect s i j l A) ≫ faceDefect u l k n C =
    hatRight v (faceDefect t j k m D) ≫ faceDefect v i m n E := by
  rw [← cancel_epi (s.inv ▷ z ≫ u.inv)]
  conv => rhs; rw [schedule]
  simp only [hatLeft, hatRight, faceDefect, Category.assoc, Iso.inv_hom_id_assoc,
    comp_whiskerRight, whiskerLeft_comp, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [← whisker_exchange_assoc A k.hom, ← Category.assoc (A ▷ Z), tet, Category.assoc, Category.assoc]
  simp only [whisker_exchange_assoc, associator_naturality_left_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    whiskerLeft_inv_hom_assoc]

/-- The four missing-face inferences. Whiskering is faithful in a bigroupoid. -/
theorem defect_propagation (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (hz : Function.Injective (fun f : p ⟶ p => f ▷ z))
    (hx : Function.Injective (fun f : q ⟶ q => x ◁ f))
    (A : p ⟶ p) (D : q ⟶ q) (C E : r ⟶ r)
    (h : hatLeft u A ≫ C = hatRight v D ≫ E) :
    (D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → A = 𝟙 _) ∧
    (A = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → D = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → E = 𝟙 _ → C = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl rfl rfl
    apply hz
    simpa [hatLeft, hatRight] using
      congrArg (fun f => u.inv ≫ f ≫ u.hom) h
  · rintro rfl rfl rfl
    apply hx
    simpa [hatLeft, hatRight] using
      congrArg (fun f => v.inv ≫ f ≫ v.hom) h.symm
  · rintro rfl rfl rfl
    simpa [hatLeft, hatRight] using h
  · rintro rfl rfl rfl
    simpa [hatLeft, hatRight] using h.symm

end NaturalCoherence.AppendixA
