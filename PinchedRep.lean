module

public import PinchedTetra

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Simplicial
namespace NaturalCoherence.PinchedLocal
open Pinched GeometricTrackClasses
noncomputable section
variable {K : KanComplex} {a b : K.Obj}
variable {x y z : (M K a b) _⦋0⦌}
open SSet.FundamentalGroupoid


lemma mult (f : E x y) (g : E y z) : ∃ h : E x z, homMk f ≫ homMk g = homMk h := by
  obtain ⟨h,hh⟩ := onto (K.transPath2 (cell f) (cell g))
  refine ⟨h,law ?_⟩
  unfold Faces
  rw [hh]
  exact K.transFillerTetrahedron _ _

lemma invert (f : E x y) : ∃ h : E y x, inv (homMk f) = homMk h := by
  obtain ⟨h,hh⟩ := onto (K.symmPath2 (cell f))
  refine ⟨h,?_⟩
  apply (cancel_epi (homMk f)).mp
  rw [IsIso.hom_inv_id,← homMk_id]
  symm
  apply law
  unfold Faces
  rw [hh,cell_id]
  exact K.symmTetrahedron _

theorem represent {u v : (M K a b).FundamentalGroupoid} (m : u ⟶ v) :
    ∃ f : E (K := K) (a := a) (b := b) u.pt v.pt, m = homMk f := by
  induction m using SSet.FundamentalGroupoid.hom_rec with
  | homMk f => exact ⟨f,rfl⟩
  | inv m h =>
    obtain ⟨f,rfl⟩ := h
    exact invert f
  | comp m n h k =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := k
    exact mult f g

theorem equal {f g : E x y} (w : K.Path3 (cell f) (cell g)) : homMk f = homMk g := by
  have t : Faces (SSet.Edge.id x) g f := by
    unfold Faces
    rw [cell_id]
    exact w.toTetrahedron
  have h := law t
  rw [homMk_id,Category.id_comp] at h
  exact h.symm
end
end NaturalCoherence.PinchedLocal
