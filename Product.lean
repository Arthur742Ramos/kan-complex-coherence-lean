module

public import LoopIso
public import LoopTransport
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.Actual
open QuasiCore SpaceWeakMaps PresheafEvaluation
noncomputable section
universe u
set_option maxHeartbeats 1400000
variable {T : Type u}
abbrev Ω (T : Type u) := LMap kl (marked T) (marked T)
def loops (T : Type u) : disc (ULift.{u+1} (Equiv.Perm T)) ≅ Ω T :=
  loopIso T ≪≫ move (atPoint Q).symm (w T)
def labels (T : Type u) : Equiv.Perm T ≃ π₀ (Ω T) :=
  (Equiv.ulift.symm.trans (discretePi _)).trans (π₀Functor.mapIso (loops T)).toEquiv

lemma transport {A B : SSet.{u+1}} (i : A ≅ B) (x : A _⦋0⦌)
    {S : Type (u+1)} (d : disc S ≅ LMap A x x) (s : S) (f : A.Edge x x)
    (h : d.hom.app (op ⦋0⦌) s = (lmapZeroEquivEdge _ _).symm f) :
    lmapZeroEquivEdge _ _ ((d ≪≫ move i x).hom.app (op ⦋0⦌) s) = f.map i.hom := by
  change lmapZeroEquivEdge _ _ ((lmapMap i.hom x x).app (op ⦋0⦌) (d.hom.app _ s)) = _
  rw [h]
  rfl

lemma onto {A : SSet.{u+1}} {S : Type u} (d : disc (ULift.{u+1} S) ≅ A) (p : A _⦋0⦌) :
    ∃ s : S, d.hom.app (op ⦋0⦌) (ULift.up s) = p := by
  obtain ⟨s,hs⟩ := (d.app (op ⦋0⦌)).toEquiv.surjective p
  exact ⟨(s : ULift.{u+1} S).down, hs⟩

def point (f : Equiv.Perm T) : (Ω T) _⦋0⦌ :=
  (loops T).hom.app (op ⦋0⦌) (ULift.up f)
lemma edge_point (f : Equiv.Perm T) :
    lmapZeroEquivEdge (marked T) (marked T) (point f) = (perm f).map (atPoint Q).inv := by
  have e : (loopIso T).hom.app (op ⦋0⦌) (ULift.up f) = vert (ULift.up f) :=
    HomotopyDiagonal.discTo_app_zero (X := M T) id _
  exact transport (atPoint Q).symm (w T) (loopIso T) (ULift.up f) (perm f) e

lemma point_onto (p : (Ω T) _⦋0⦌) : ∃ f : Equiv.Perm T, point f = p :=
  onto (loops T) p

@[instance_reducible] def loopGroup (T : Type u) : Group (π₀ (Ω T)) := (labels T).symm.group
attribute [local instance] loopGroup
def classify (T : Type u) : π₀ (Ω T) ≃* Equiv.Perm T := (labels T).symm.mulEquiv
def pair : π₀ (Ω (ULift.{u} Bool)) ≃* Multiplicative (ZMod 2) :=
  (classify _).trans pairGroup

theorem product (p q r : (Ω T) _⦋0⦌) :
    Nonempty (Edge.CompStruct (lmapZeroEquivEdge _ _ p) (lmapZeroEquivEdge _ _ q)
      (lmapZeroEquivEdge _ _ r)) ↔ π₀.mk q * π₀.mk p = π₀.mk r := by
  obtain ⟨f,rfl⟩ := point_onto p
  obtain ⟨g,rfl⟩ := point_onto q
  obtain ⟨h,rfl⟩ := point_onto r
  rw [edge_point, edge_point, edge_point, ← (classify T).injective.eq_iff, map_mul]
  have a (k : Equiv.Perm T) : classify T (π₀.mk (point k)) = k := (labels T).symm_apply_apply k
  rw [a,a,a,← mul]
  constructor
  · rintro ⟨c⟩
    let i := atPoint Q.{u}
    have e : Nonempty (Edge.CompStruct ((perm f).map (i.inv ≫ i.hom))
        ((perm g).map (i.inv ≫ i.hom)) ((perm h).map (i.inv ≫ i.hom))) := ⟨c.map i.hom⟩
    rw [i.inv_hom_id] at e
    exact e
  · rintro ⟨c⟩
    exact ⟨c.map (atPoint Q).inv⟩
end
end NaturalCoherence.Actual
