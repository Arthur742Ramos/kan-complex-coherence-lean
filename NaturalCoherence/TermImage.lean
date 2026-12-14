module

public import NaturalCoherence.LambdaRestricted

@[expose] public section

namespace NaturalCoherence.Lambda
open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Term

theorem admissible_app (a : TM) : termModel.Adm (termModel.ev a) :=
  termModel.adm_den (app (var 1) (var 0)) (fun _ => a)

noncomputable def imageEquiv : TM ≃ { f : TM → TM // termModel.Adm f } where
  toFun a := ⟨termModel.ev a, admissible_app a⟩
  invFun f := termModel.ab f.val f.property
  left_inv a := termModel.ab_ev a _
  right_inv f := Subtype.ext (funext (termModel.ev_ab f.val f.property))

theorem image_exact (f : TM → TM) :
    termModel.Adm f ↔ ∃ a, termModel.ev a = f := by
  constructor
  · intro h
    exact ⟨_, funext (termModel.ev_ab f h)⟩
  · rintro ⟨a,rfl⟩
    exact admissible_app a

theorem common_equality (I : Type*) (X : I → Type) (D : ∀ i, ExtAdmLambdaModel (X i))
    (M N : Term) :
    ((∀ ρ, termModel.den M ρ = termModel.den N ρ) ∧
      ∀ i ρ, (D i).den M ρ = (D i).den N ρ) ↔ BetaEtaConv M N := by
  constructor
  · exact fun h => (termModel_complete M N).mp (h.1 generic)
  · exact fun h => ⟨termModel.conv_sound h, fun i => (D i).conv_sound h⟩
end NaturalCoherence.Lambda
