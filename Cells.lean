module

public import DiscreteTarget

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed
namespace NaturalCoherence.TensorTest
open QuasiCore Localized
noncomputable section
universe u
variable {Q : SSet.{u+1}} [Q.Quasicategory] (L : SSet.{u} ⥤ Ho Q)
abbrev M (X Y : SSet.{u}) := LMap Q (L.obj X).pt (L.obj Y).pt

/-- The tensor adjunction on classes, tested on the cells and attaching maps.
The large and small copies of each standard shape have the same dimension. -/
structure Cells where
  kan : ∀ X Y, KanComplex (M L X Y)
  disk : ∀ (n : ℕ) (X Y : SSet.{u}), π₀ ((ihom Δ[n]).obj (M L X Y)) ≃
    (L.obj (Δ[n] ⊗ X) ⟶ L.obj Y)
  bd : ∀ (n : ℕ) (X Y : SSet.{u}), π₀ ((ihom (∂Δ[n] : SSet)).obj (M L X Y)) ≃
    (L.obj ((∂Δ[n] : SSet) ⊗ X) ⟶ L.obj Y)
  natural : ∀ (n : ℕ) (X Y : SSet.{u}) (g : Δ[n] ⟶ M L X Y),
    bd n X Y (π₀.mk (vtx ((∂Δ[n]).ι ≫ g))) =
      L.map ((∂Δ[n]).ι ▷ X) ≫ disk n X Y (π₀.mk (vtx g))

def Flat (X : SSet.{u}) := ∀ n : ℕ, ∀ b : (∂Δ[n+2] : SSet.{u}) ⟶ X,
    ∃ f : Δ[n+2] ⟶ X, (∂Δ[n+2]).ι ≫ f = b

variable [L.IsLocalization weak]
theorem flat (E : Cells L) (X : SSet.{u}) (T : Type u) : Flat (M L X (disc T)) := by
  letI := E.kan X (disc T)
  intro n b
  obtain ⟨f,hf⟩ := extend L _ (bij n X) T (E.bd (n+2) X (disc T) (π₀.mk (vtx b)))
  obtain ⟨a,ha⟩ := π₀.mk_surjective ((E.disk (n+2) X (disc T)).symm f)
  have e : π₀.mk (vtx ((∂Δ[n+2]).ι ≫ ev a)) = π₀.mk (vtx b) := by
    apply (E.bd (n+2) X (disc T)).injective
    rw [E.natural,vtx_ev,ha,Equiv.apply_symm_apply]
    exact hf
  obtain ⟨g,hg,_⟩ := homotopy_extension _ _ _ e
  exact ⟨g,hg⟩
end
end NaturalCoherence.TensorTest

