module

public import CorePi

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.CorePi
open QuasiCore SSet.FundamentalGroupoid
noncomputable section
universe u
variable {Q : SSet.{u}} [Q.Quasicategory]
variable {x y z : (V Q) _⦋0⦌}
lemma rel {f : (V Q).Edge x y} {g : (V Q).Edge y z} {h : (V Q).Edge x z}
    (e : value f ≫ value g = value h) : homMk f ≫ homMk g = homMk h :=
  (Classical.choice (comp e)).homMk_comp
lemma invEdge (f : (V Q).Edge x y) [IsIso (value f)] :
    ∃ g : (V Q).Edge y x, value g = inv (value f) := present (x := y) (y := x) _
lemma prodEdge (f : (V Q).Edge x y) (g : (V Q).Edge y z) [IsIso (value f)] [IsIso (value g)] :
    ∃ l : (V Q).Edge x z, value l = value f ≫ value g := present (x := x) (y := z) _
lemma represent {a b : (V Q).FundamentalGroupoid} (m : a ⟶ b) :
    ∃ f : (V Q).Edge a.pt b.pt, m = homMk f := by
  induction m using SSet.FundamentalGroupoid.hom_rec with
  | homMk f => exact ⟨f,rfl⟩
  | inv m h =>
    obtain ⟨f,rfl⟩ := h
    haveI := iso f
    obtain ⟨g,hg⟩ := invEdge f
    refine ⟨g,(cancel_epi (homMk f)).mp ?_⟩
    rw [IsIso.hom_inv_id,← homMk_id]
    exact (rel (by rw [hg,one,IsIso.hom_inv_id])).symm
  | comp m n h k =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := k
    haveI := iso f
    haveI := iso g
    obtain ⟨l,hl⟩ := prodEdge f g
    exact ⟨l,rel hl.symm⟩
def obj (x : (V Q) _⦋0⦌) : Core (Ho Q) := ⟨hoObj x.val⟩
def arrow (f : (V Q).Edge x y) : obj x ⟶ obj y :=
  ⟨@asIso _ _ _ _ (value f) (iso f)⟩
lemma law {f : (V Q).Edge x y} {g : (V Q).Edge y z} {h : (V Q).Edge x z}
    (t : Edge.CompStruct f g h) : arrow f ≫ arrow g = arrow h := by
  apply Core.hom_ext
  exact hoHom_comp (t.map (core Q).ι)
def read (Q : SSet.{u}) [Q.Quasicategory] : (V Q).FundamentalGroupoid ⥤ Core (Ho Q) :=
  desc obj (fun f => arrow f) (fun t => law t)
lemma read_map (f : (V Q).Edge x y) : (read Q).map (homMk f) = arrow f :=
  desc_map_homMk _ _ _ _
end
end NaturalCoherence.CorePi

