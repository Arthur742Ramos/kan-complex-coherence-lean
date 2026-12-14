module

public import NaturalCoherence.AppendixATracks

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan
open scoped unitInterval
namespace NaturalCoherence.Sweep
noncomputable section

theorem monotone_mix (f g : I → I) (hf : Monotone f) (hg : Monotone g) (s : I) :
    Monotone (fun t => (1 - (s : ℝ)) * (f t : ℝ) + (s : ℝ) * (g t : ℝ)) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (hf h) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (hg h) s.2.1)

theorem affine (K : KanComplex) {a b c : K.Obj} {p : K.PathSpace a b}
    {q : K.PathSpace b c} {r : K.PathSpace a c} (τ : K.Triangle p r q) (s t : I) :
    K.realizedTriangleHomotopy τ (s,t) = K.toSimplicialSet.characteristicMap 2 τ.simplex
      (SimplexCategory.mix (SimplexCategory.mk 2) s ((firstEdge.trans secondEdge) t) (diagonal t)) := rfl

theorem endpoints (K : KanComplex) {a b c : K.Obj} {p : K.PathSpace a b}
    {q : K.PathSpace b c} {r : K.PathSpace a c} (τ : K.Triangle p r q) (t : I) :
    K.realizedTriangleHomotopy τ (0,t) = (K.realizedEdge p).trans (K.realizedEdge q) t ∧
    K.realizedTriangleHomotopy τ (1,t) = K.realizedEdge r t :=
  ⟨(K.realizedTriangleHomotopy τ).map_zero_left _,(K.realizedTriangleHomotopy τ).map_one_left _⟩
end
end NaturalCoherence.Sweep
