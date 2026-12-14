module

public import NaturalCoherence.KleisliNerve
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.CategoryTheory.Quotient

@[expose] public section


open CategoryTheory Simplicial SSet Opposite MonoidalCategory

universe u

namespace NaturalCoherence.KleisliSpaces

open QuasiCore PresheafKleisli KleisliNerve

/-! ### (a) Topological spaces, products and homeomorphisms -/

instance discrete_forget_faithful : (TopCat.discrete.{u} ⋙ forget TopCat.{u}).Faithful where
  map_injective {X Y} f g h := by
    ext x
    exact congrArg (fun k : (TopCat.discrete.{u} ⋙ forget TopCat.{u}).obj X ⟶
      (TopCat.discrete.{u} ⋙ forget TopCat.{u}).obj Y => k x) h

/-- The comparison structure for the model of the Kleisli construction at the point whose
`1`-morphisms are topological spaces, with composition the product and `2`-morphisms the
homeomorphisms. -/
noncomputable def topComparison :
    KleisliDiscreteComparison (NaturalCoherence.KleisliNerve TopCat.{u}) (pt TopCat.{u}) :=
  kleisliDiscreteComparison TopCat.discrete.{u} (forget TopCat.{u})

/-- **The pseudofunctor nerve of `B(Core TopCat, ×)` does not have empty-or-contractible mapping
spaces.** -/
theorem not_emptyOrContractibleMaps_kleisliNerve_topCat :
    ¬ EmptyOrContractibleMaps (NaturalCoherence.KleisliNerve TopCat.{u}) :=
  not_emptyOrContractibleMaps_kleisliNerve TopCat.discrete.{u} (forget TopCat.{u})

/-! ### Monoidal structure on a quotient category -/

section MonoidalQuotient

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A relation on morphisms compatible with the tensor product. -/
class TensorCompatible (r : HomRel C) : Prop where
  tensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f f' : X₁ ⟶ Y₁) (g g' : X₂ ⟶ Y₂),
    r f f' → r g g' → r (f ⊗ₘ g) (f' ⊗ₘ g')

variable (r : HomRel C) [Congruence r] [TensorCompatible r]

/-- The tensor product of morphisms of the quotient category. -/
def qTensorHom {X₁ Y₁ X₂ Y₂ : Quotient r} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.as ⊗ X₂.as⟩ : Quotient r) ⟶ ⟨Y₁.as ⊗ Y₂.as⟩ :=
  Quot.liftOn₂ (f : Quotient.Hom r X₁ Y₁) (g : Quotient.Hom r X₂ Y₂)
    (fun f g => (Quotient.functor r).map (f ⊗ₘ g))
    (fun f g g' h => CategoryTheory.Quotient.sound r (TensorCompatible.tensor f f g g'
      (Congruence.equivalence.refl f) ((HomRel.compClosure_iff_self r _ _).1 h)))
    (fun f f' g h => CategoryTheory.Quotient.sound r (TensorCompatible.tensor f f' g g
      ((HomRel.compClosure_iff_self r _ _).1 h) (Congruence.equivalence.refl g)))

instance quotientMonoidalStruct : MonoidalCategoryStruct (Quotient r) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  whiskerLeft X _ _ f := qTensorHom r (𝟙 X) f
  whiskerRight f Y := qTensorHom r f (𝟙 Y)
  tensorHom f g := qTensorHom r f g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := (Quotient.functor r).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (Quotient.functor r).mapIso (λ_ X.as)
  rightUnitor X := (Quotient.functor r).mapIso (ρ_ X.as)

/-- **The monoidal structure on a quotient category** by a tensor-compatible congruence: all
structure is the image of that of `C` under the quotient functor. -/
instance quotientMonoidal : MonoidalCategory (Quotient r) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      rintro ⟨X⟩ ⟨Y⟩
      exact congrArg (Quotient.functor r).map (id_tensorHom_id X Y))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by
      rintro ⟨X₁⟩ ⟨Y₁⟩ ⟨Z₁⟩ ⟨X₂⟩ ⟨Y₂⟩ ⟨Z₂⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
      exact congrArg (Quotient.functor r).map (tensorHom_comp_tensorHom f₁ f₂ g₁ g₂))
    (associator_naturality := by
      rintro ⟨X₁⟩ ⟨X₂⟩ ⟨X₃⟩ ⟨Y₁⟩ ⟨Y₂⟩ ⟨Y₃⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
      exact congrArg (Quotient.functor r).map (associator_naturality f₁ f₂ f₃))
    (leftUnitor_naturality := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
      exact congrArg (Quotient.functor r).map
        (show (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f by simp [id_tensorHom]))
    (rightUnitor_naturality := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
      exact congrArg (Quotient.functor r).map
        (show (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f by simp [tensorHom_id]))
    (pentagon := by
      rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩
      exact congrArg (Quotient.functor r).map
        (show ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
          (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom by simp [id_tensorHom, tensorHom_id]))
    (triangle := by
      rintro ⟨X⟩ ⟨Y⟩
      exact congrArg (Quotient.functor r).map
        (show (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y) by
          simp [id_tensorHom, tensorHom_id]))

end MonoidalQuotient

end NaturalCoherence.KleisliSpaces
