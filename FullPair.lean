module

public import Recover

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}

open QuasiCore
abbrev a (T : Type u) : (nerve K.{u}) _⦋0⦌ := nerveEquiv.symm (D T)
abbrev v (T : Type u) : Q.{u} _⦋0⦌ := embed.app _ (a T)
variable {T : Type u}
theorem liftSimplex (s : Q.{u} _⦋n⦌)
    (h : ∀ i, Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s = v T) :
    ∃ t : (nerve K.{u}) _⦋n⦌, embed.app _ t = s := by
  refine ⟨read (n := n) s, right (T := T) _ ?_⟩
  intro i
  exact obj (n := n) s i.as.down (h _)

lemma edgeLift (f : Q.{u}.Edge (v T) (v T)) :
    ∃ g : (nerve K.{u}).Edge (a T) (a T), g.map embed = f := by
  obtain ⟨t,ht⟩ := liftSimplex (T := T) f.edge (by
    intro i
    fin_cases i
    · erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ 1 by ext j; fin_cases j; rfl]; exact f.src_eq
    · erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ 0 by ext j; fin_cases j; rfl]; exact f.tgt_eq)
  refine ⟨⟨t,inject _ ?_,inject _ ?_⟩,?_⟩
  · exact ((embed.naturality_apply (SimplexCategory.δ 1).op t).trans
      (congrArg (Q.δ 1) ht)).trans f.src_eq
  · exact ((embed.naturality_apply (SimplexCategory.δ 0).op t).trans
      (congrArg (Q.δ 0) ht)).trans f.tgt_eq
  · exact Edge.ext ht

lemma compLift {f g h : (nerve K.{u}).Edge (a T) (a T)}
    (c : Edge.CompStruct (f.map embed) (g.map embed) (h.map embed)) :
    Nonempty (Edge.CompStruct f g h) := by
  have vertex (i : Fin 3) :
      Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op c.simplex = v T := by
    have z (j : Fin 3) (k : Fin 2)
        (e : SimplexCategory.const ⦋0⦌ ⦋2⦌ i = SimplexCategory.δ k ≫ SimplexCategory.δ j)
        (w : Q.δ k (Q.δ j c.simplex) = v T) : Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op c.simplex = v T := by
      rw [e,op_comp,Functor.map_comp,types_comp_apply];exact w
    fin_cases i
    · exact z 2 1 (by ext i; fin_cases i; rfl) (by rw [c.d₂];exact (f.map embed).src_eq)
    · exact z 2 0 (by ext i; fin_cases i; rfl) (by rw [c.d₂];exact (f.map embed).tgt_eq)
    · exact z 0 0 (by ext i; fin_cases i; rfl) (by rw [c.d₀];exact (g.map embed).tgt_eq)
  obtain ⟨t,ht⟩ := liftSimplex c.simplex vertex
  have face (i : Fin 3) : embed.app _ ((nerve K).δ i t) = Q.δ i c.simplex :=
    (embed.naturality_apply (SimplexCategory.δ i).op t).trans (congrArg (Q.δ i) ht)
  exact ⟨⟨t,inject _ ((face 2).trans c.d₂),inject _ ((face 0).trans c.d₀),inject _ ((face 1).trans c.d₁)⟩⟩

end
end NaturalCoherence.Actual

