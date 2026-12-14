module

public import Marked
public import PointedGroups
public import Coordinates

@[expose] public section

open CategoryTheory Simplicial TopCat
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Pointed
open HigherLambdaModel.Lambda.ExtensionalKan Stick
noncomputable section
set_option maxHeartbeats 1000000
variable {T : TopCat.{0}} (x : T)
abbrev B := (ChosenKan.ofKanComplex (K x)).toNKan
abbrev v : (B x).Obj := a x

def loops : (Pinch.N (K x) (a x) (a x)).ordinary ≅
    TopCat.toSSet.obj (TopCat.of (_root_.Path x x)) :=
  Pinch.iso _ _ _ ≪≫ Endpoint.basedPath x

def pointed (n : ℕ) :
    π_ (n+1) _ ((B x).toSimplicialSet.realizedVertex (v x)) ≃*
      π_ (n+1) (Real x) (vertex x) :=
  transport (changeModel (K x)) (base (K x) (a x)) n

def full (n : ℕ) :
    π_ (n+1) _ ((B x).toSimplicialSet.realizedVertex (v x)) ≃* π_ (n+1) T x :=
  (pointed x n).trans (realization x n)

theorem onLoops (n : ℕ) (p : Ω^ (Fin (n+1)) _ ((B x).toSimplicialSet.realizedVertex (v x))) :
    full x n ⟦p⟧ = ⟦post (evaluation x) (eval_vertex x)
      (post (changeModel (K x)).hom (base (K x) (a x)) p)⟧ := by
  change realization x n (pointed x n ⟦p⟧) = _
  rw [canonical]
  rfl

def Result (G : Type) [Group G] : Prop :=
  ∀ (F : NewFillers (B x)) (p q : F.model.PathSpace (v x) (v x)),
    Nonempty ((F.model.realizedEdge p).Homotopy (_root_.Path.refl _)) →
    Nonempty ((F.model.realizedEdge q).Homotopy (_root_.Path.refl _)) →
    Coordinates F.model G p q

theorem result {G : Type} [Group G] (e : π_ 2 (Real x) (vertex x) ≃* G) : Result x G :=
  fun F _ _ => coordinates F.model ((pointed x 1).trans e)

theorem manuscript :
    Result south2 (Multiplicative ℤ) ∧
    (∀ y : CoveringLift.S1, Result y (Multiplicative (ZMod 1))) ∧
    (∀ y : ActualSpheres.SphT 2, Result y (Multiplicative (ZMod 1))) :=
  ⟨result _ integerGroup,fun y => result _ (trivialGroup (circleZero y)),
    fun y => result _ (trivialGroup (threeZero y))⟩
end
end NaturalCoherence.Pointed
