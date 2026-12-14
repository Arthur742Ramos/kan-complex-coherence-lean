module

public import Arrows

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
open QuasiCore
variable {T : Type u}

lemma invCode (f : Equiv.Perm T) : IsInvEdge (code f).edge := by
  obtain ⟨l⟩ := law.mpr (show f.symm ∘ f = id from funext f.symm_apply_apply)
  obtain ⟨r⟩ := law.mpr (show f ∘ f.symm = id from funext f.apply_symm_apply)
  rw [code_id] at l r
  let e : Edge.InvStruct (code f) := ⟨code f.symm,l,r⟩
  exact ⟨e.ofEq rfl⟩
lemma mem (f : Equiv.Perm T) : (code f).edge ∈ (core Q).obj (op ⦋1⦌) := by
  obtain ⟨l⟩ := law.mpr (show f.symm ∘ f = id from funext f.symm_apply_apply)
  have p := mem_core_two l.simplex (by rw [l.d₀];exact invCode _)
    (by rw [l.d₁];exact invCode (Equiv.refl T)) (by rw [l.d₂];exact invCode _)
  rw [← l.d₂]
  exact (core Q).map (SimplexCategory.δ 2).op p

def perm (f : Equiv.Perm T) : V.Edge (w T) (w T) :=
  ⟨⟨(code f).edge,mem f⟩,Subtype.ext (code f).src_eq,Subtype.ext (code f).tgt_eq⟩

lemma bij : Function.Bijective (perm (T := T)) := by
  constructor
  · intro f g e
    exact Equiv.ext (congrFun (code_inj (congrArg (fun t => t.map (core Q).ι) e)))
  · intro e
    obtain ⟨f,hf⟩ := code_onto (T := T) (e.map (core Q).ι)
    have h : IsInvEdge (code f).edge := by rw [hf]; exact isInvEdge_of_mem_core e.edge.property
    obtain ⟨u⟩ := h
    exact ⟨Equiv.ofBijective f (reversible (u.ofEq rfl)),
      Edge.ext (Subtype.ext (congrArg (fun t => t.edge) hf))⟩

theorem mul {f g h : Equiv.Perm T} :
    Nonempty (Edge.CompStruct (perm f) (perm g) (perm h)) ↔ g * f = h := by
  constructor
  · rintro ⟨c⟩
    have eq := law (f := f) (g := g) (h := h) |>.mp ⟨c.map (core Q).ι⟩
    exact Equiv.ext (congrFun eq)
  · intro e
    obtain ⟨t⟩ := law (f := f) (g := g) (h := h) |>.mpr (congrArg (fun k : Equiv.Perm T => (k : T → T)) e)
    have p := mem_core_two t.simplex (by rw [t.d₀]; exact invCode g)
      (by rw [t.d₁];exact invCode h) (by rw [t.d₂];exact invCode f)
    exact ⟨⟨⟨t.simplex,p⟩,Subtype.ext t.d₂,Subtype.ext t.d₀,Subtype.ext t.d₁⟩⟩

end
end NaturalCoherence.Actual

