module

public import Descent
public import SplitClasses

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

open SplitClasses RealObstruction

lemma sendMul {X Y : SSet.{0}} {a : X _⦋0⦌} {b : Y _⦋0⦌}
    (i : X ⟶ Y) (e : i.app _ a = b) {p q r : X.PtSimplex (n+1) a}
    (m : PtSimplex.MulStruct p q r (Fin.last n)) :
    Nonempty (PtSimplex.MulStruct (send i e p) (send i e q) (send i e r) (Fin.last n)) := by
  exact ⟨{ map := m.map ≫ i
           δ_castSucc_castSucc_map := by rw [← Category.assoc,m.δ_castSucc_castSucc_map];rfl
           δ_succ_castSucc_map := by rw [← Category.assoc,m.δ_succ_castSucc_map];rfl
           δ_succ_succ_map := by rw [← Category.assoc,m.δ_succ_succ_map];rfl
           δ_map_of_lt := fun j h => by rw [← Category.assoc,m.δ_map_of_lt _ h,const_comp,e]
           δ_map_of_gt := fun j h => by rw [← Category.assoc,m.δ_map_of_gt _ h,const_comp,e] }⟩

abbrev K (x : T) := basedSingular T x
abbrev a (x : T) := basePt (pt x)
abbrev Real (x : T) := SSet.toTop.obj (K x)
def vertex (x : T) : Real x :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app (K x)).app _ (a x))
lemma vEq (x : T) : (sSetTopAdj.unit.app (K x)).app _ (a x) = pt (vertex x) :=
  (Equiv.symm_apply_apply _ _).symm
abbrev C (x : T) (n : ℕ) := HomotopyClasses (K x) (n+1) (a x)
def realClasses (x : T) (n : ℕ) : C x n ≃ H (vertex x) (n+1) :=
  Equiv.ofBijective (act _ (vEq x) n) (unitBij (vEq x))
def source (x : T) (n : ℕ) : C x n ≃ π_ (n+1) (Real x) (vertex x) :=
  (realClasses x n).trans (equiv _ _)
def target (x : T) (n : ℕ) : C x n ≃ π_ (n+1) T x :=
  (homotopyClassesEquiv (pt x) n).trans (equiv _ _)
end
end NaturalCoherence.Stick
