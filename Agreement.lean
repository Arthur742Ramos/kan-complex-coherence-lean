module

public import TensorLoops

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.TensorTest
open QuasiCore CorePi Localized SSet.FundamentalGroupoid
noncomputable section
universe u
variable {Q : SSet.{u}} [Q.Quasicategory]
def asLoop {x : (V Q) _⦋0⦌} (p : (Loops x) _⦋0⦌) :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk x) :=
  CategoryTheory.End.of (homMk (evalEdge p))
lemma agreement (x : (V Q) _⦋0⦌) (p : (Loops x) _⦋0⦌) :
    loopAut x (asLoop p) = classes x (π₀.mk p) :=
  congrArg (fun i : obj x ⟶ obj x => CategoryTheory.Aut.of i.iso) (read_map (evalEdge p))

def correspondence (x : (V Q) _⦋0⦌) :
    π₀ (Loops x) ≃ CategoryTheory.End (SSet.FundamentalGroupoid.mk x) :=
  (classes x).trans (loopAut x).symm.toEquiv
lemma correspondence_edge (x : (V Q) _⦋0⦌) (p : (Loops x) _⦋0⦌) :
    correspondence x (π₀.mk p) = asLoop p := by
  apply (loopAut x).injective
  exact ((loopAut x).apply_symm_apply _).trans (agreement x p).symm
lemma multiplication (x : (V Q) _⦋0⦌) (p q r : (Loops x) _⦋0⦌)
    (t : Edge.CompStruct (evalEdge p) (evalEdge q) (evalEdge r)) :
    correspondence x (π₀.mk r) = correspondence x (π₀.mk q) * correspondence x (π₀.mk p) := by
  rw [correspondence_edge,correspondence_edge,correspondence_edge]
  exact congrArg CategoryTheory.End.of t.homMk_comp.symm
end
end NaturalCoherence.TensorTest

