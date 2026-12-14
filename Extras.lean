module

public import NaturalCoherence.NativeDecoratedExample
public import NaturalCoherence.NativeDecoratedFree

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.NativeDecorated
noncomputable section
def Independent {X : SSet.{0}} (D : DecoratedFill X) :=
  ∀ {n : ℕ} {i : Fin (n+2)} (h : (Λ[n+1,i] : SSet.{0}) ⟶ X) (e e' : ℕ → X _⦋n⦌),
    D.fill h e = D.fill h e'
theorem ordinary (K : ChosenKan.{0}) : Independent (NativeFree.chosenDecorated K) :=
  fun _ _ _ => rfl

abbrev S₀ := indiscTwisted.toSimplicialSet.ordinary
abbrev twisted : DecoratedFill S₀ := fillEquiv _ indiscTwisted.nativeFill
theorem fails (D : DecoratedFill S₀) (hD : Independent D) :
    ¬ DecoratedStrict (𝟙 S₀) D twisted := by
  intro g
  obtain ⟨h,e,e',hneq⟩ := indisc_decorated_fill_depends_on_extra
  have eq (a : ℕ → S₀ _⦋0⦌) : D.fill h a = twisted.fill h a := by
    have h' := g h a
    rw [Category.comp_id,Category.comp_id] at h'
    exact h'
  exact hneq ((eq e).symm.trans ((hD h e e').trans (eq e')))
end
end NaturalCoherence.NativeDecorated
