module

public import LoopEdges
public import LoopAut

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.TensorTest
open QuasiCore CorePi
noncomputable section
universe u
variable {Q : SSet.{u}} [Q.Quasicategory]
variable (x : (V Q) _⦋0⦌)
abbrev Loops := LMap (V Q) x x
def label (p : (Loops x) _⦋0⦌) : CategoryTheory.Aut (hoObj x.val) :=
  CategoryTheory.Aut.of (arrow (evalEdge p)).iso
lemma same (p q : (Loops x) _⦋0⦌) (f : (Loops x).Edge p q) : label x p = label x q := by
  have h := law (triangle f)
  have e : value (evalEdge p) ≫ value (Edge.id x) = value (evalEdge q) :=
    congrArg (fun i => i.iso.hom) h
  erw [one,Category.comp_id] at e
  apply CategoryTheory.Aut.isoEquiv.injective
  exact Iso.ext e
lemma path {p q : (Loops x) _⦋0⦌} (h : label x p = label x q) :
    Nonempty ((Loops x).Edge p q) := by
  have e : value (evalEdge p) = value (evalEdge q) :=
    congrArg (fun i => i.asIso.hom) h
  obtain ⟨t⟩ := comp (f := evalEdge p) (g := Edge.id x) (h := evalEdge q)
    (by erw [one,Category.comp_id,e])
  exact ⟨ofTriangle t⟩

def classes : π₀ (Loops x) ≃ CategoryTheory.Aut (hoObj x.val) := by
  refine Equiv.ofBijective (π₀.lift (label x) (same x)) ⟨?_,?_⟩
  · intro a b
    induction a using π₀.rec with | mk p =>
    induction b using π₀.rec with | mk q =>
    intro h
    exact π₀.sound (Classical.choice (path x (p := p) (q := q) h))
  · intro a
    obtain ⟨f,hf⟩ := present (x := x) (y := x) a.asIso.hom
    obtain ⟨p,rfl⟩ := (lmapZeroEquivEdge x x).surjective f
    refine ⟨π₀.mk p,CategoryTheory.Aut.isoEquiv.injective ?_⟩
    exact Iso.ext hf
end
end NaturalCoherence.TensorTest

