module

public import BasedResult
public import Exclude
public import NaturalCoherence.TowerGroups

@[expose] public section

open CategoryTheory Limits SSet Simplicial TopCat
open scoped Topology Topology.Homotopy MonoidalClosed
namespace NaturalCoherence.Pointed
open ActualSpheres SphereQuotient QuasiCore CHPOBridge
noncomputable section
universe u

theorem locallyKan (X Y : Actual.K.{u}) :
    KanComplex ((ihom X.obj).obj Y.obj) := by
  haveI : KanComplex Y.obj := Y.property
  infer_instance

theorem spherePositive (n : ℕ) :
    ¬ Subsingleton (π_ (n+1) (SphT n) (south n)) :=
  fun h => ActualSpheres.not_subsingleton n
    ((Stick.equiv (T := SphT n) (south n) n).subsingleton_congr.mpr h)

theorem noSurvival {X : SSet.{0}} (h : IsHPO X) (n : ℕ)
    (x : SSet.toTop.obj (core X : SSet.{0})) :
    ¬ ∃ f : π_ (n+1) (SphT n) (south n) →
      π_ (n+1) (SSet.toTop.obj (core X : SSet.{0})) x, Function.Injective f := by
  rintro ⟨f,hf⟩
  exact spherePositive n ⟨fun a b => hf ((h.positive_groups x _ (Nat.succ_pos n)).elim _ _)⟩

theorem noSummand {X : SSet.{0}} (h : IsHPO X) (n : ℕ)
    {Y : TopCat.{0}} (e : SphT n ≅ Y) :
    IsEmpty ((core X : SSet.{0}) ≅ (TopCat.toSSet.obj Y ⨿ Δ[0])) := by
  constructor
  intro i
  let j := TopCat.toSSet.mapIso e
  let c : Δ[0] ⟶ TopCat.toSSet.obj (SphT n) :=
    SSet.yonedaEquiv.symm (Geometric.pt (T := SphT n) (south n))
  exact core_not_retract_sphere h.2 n (j.hom ≫ coprod.inl ≫ i.inv)
    (i.hom ≫ coprod.desc j.inv c) (by simp)

theorem boundary (X : SSet.{0}) (h : IsHPO X) (n : ℕ)
    (e : SphT n ≅ SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) :
    IsEmpty ((core X : SSet.{0}) ≅
      (TopCat.toSSet.obj (SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) ⨿ Δ[0])) :=
  noSummand h n e
end
end NaturalCoherence.Pointed
