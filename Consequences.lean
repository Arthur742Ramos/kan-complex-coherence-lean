module

public import SphereGroups
public import NaturalCoherence.JoyalCore
public import NaturalCoherence.CircleCover

@[expose] public section

open CategoryTheory Simplicial SSet TopCat
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open QuasiCore SplitClasses Geometric
noncomputable section
variable {X : SSet.{0}}

def atVertex (x : X _⦋0⦌) : SSet.toTop.obj X :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ x)

def vertexClasses [KanComplex X] (x : X _⦋0⦌) (n : ℕ) :
    HomotopyClasses X (n+1) x ≃ π_ (n+1) (SSet.toTop.obj X) (atVertex x) := by
  have h : (sSetTopAdj.unit.app X).app _ x = pt (atVertex x) :=
    (Equiv.symm_apply_apply _ _).symm
  exact (Equiv.ofBijective (act _ h n) (unitBij h)).trans (equiv _ _)

theorem coreZero [X.Quasicategory] (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{0}) _⦋0⦌) (n : ℕ) :
    Subsingleton (π_ (n+1) (SSet.toTop.obj (core X : SSet.{0})) (atVertex x)) :=
  (vertexClasses x n).subsingleton_congr.mp (core_homotopyClasses_subsingleton h x n)

theorem coreFixed (h : EmptyOrContractibleMaps X) {x y : (core X : SSet.{0}) _⦋0⦌}
    (p q : (core X : SSet.{0}).Edge x y) :
    let p' := (lmapZeroEquivEdge x y).symm p
    let q' := (lmapZeroEquivEdge x y).symm q
    Nonempty (LPath2 p' q') ∧ ∀ α β : LPath2 p' q', LPath3 α β :=
  comparison_unique (allSpheresFill_iff.2 (((core_emptyOrContractibleMaps h) x y).resolve_left
    (fun he => he.false ((lmapZeroEquivEdge x y).symm p)))) _ _

theorem circleHigher (n : ℕ) (x : SSet.toTop.obj circle.{0}) :
    Subsingleton (π_ (n+2) (SSet.toTop.obj circle.{0}) x) :=
  (obstruction circle (n+1)).mp (fun b => exists_naturalFiller_circle (k := n) b) x
end
end NaturalCoherence.Stick
