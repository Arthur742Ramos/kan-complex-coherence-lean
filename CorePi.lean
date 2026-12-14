module

public import AutDisc

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.CorePi
open QuasiCore SSet.FundamentalGroupoid
noncomputable section
universe u
variable {Q : SSet.{u}} [Q.Quasicategory]
abbrev V (Q : SSet.{u}) := (core Q : SSet.{u})
variable {x y z : (V Q) _⦋0⦌}
abbrev underlying (f : (V Q).Edge x y) := f.map (core Q).ι
abbrev value (f : (V Q).Edge x y) : hoObj x.val ⟶ hoObj y.val := hoHom (underlying f)
lemma iso (f : (V Q).Edge x y) : IsIso (value f) :=
  (isInvEdge_iff_isIso (underlying f)).mp (isInvEdge_of_mem_core f.edge.property)
lemma comp {f : (V Q).Edge x y} {g : (V Q).Edge y z} {h : (V Q).Edge x z}
    (e : value f ≫ value g = value h) : Nonempty (Edge.CompStruct f g h) := by
  obtain ⟨t⟩ := (nonempty_compStruct_iff (f := underlying f) (g := underlying g)
    (h := underlying h)).mpr e
  have p := mem_core_two t.simplex (by rw [t.d₀]; exact isInvEdge_of_mem_core g.edge.property)
    (by rw [t.d₁];exact isInvEdge_of_mem_core h.edge.property)
    (by rw [t.d₂];exact isInvEdge_of_mem_core f.edge.property)
  exact ⟨⟨⟨t.simplex,p⟩,Subtype.ext t.d₂,Subtype.ext t.d₀,Subtype.ext t.d₁⟩⟩

lemma one (x : (V Q) _⦋0⦌) : value (Edge.id x) = 𝟙 _ := by
  unfold value underlying
  erw [Edge.map_id,hoHom_id]

lemma present (i : hoObj x.val ⟶ hoObj y.val) [IsIso i] :
    ∃ f : (V Q).Edge x y, value f = i := by
  obtain ⟨f,rfl⟩ := hoHom_surjective i
  have p := (isInvEdge_iff_isIso f).mpr (by infer_instance)
  obtain ⟨t⟩ := (nonempty_compStruct_iff (f := f) (g := Edge.id y.val) (h := f)).mpr
    (by rw [hoHom_id,Category.comp_id])
  have m := mem_core_two t.simplex (by rw [t.d₀,isInvEdge_iff_isIso,hoHom_id]; infer_instance)
    (by rw [t.d₁];exact p) (by rw [t.d₂];exact p)
  have hf : f.edge ∈ (core Q).obj (op ⦋1⦌) := by
    rw [← t.d₁]
    exact (core Q).map (SimplexCategory.δ 1).op m
  exact ⟨⟨⟨f.edge,hf⟩,Subtype.ext f.src_eq,Subtype.ext f.tgt_eq⟩,rfl⟩
end
end NaturalCoherence.CorePi

