module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Sum
public import NaturalCoherence.FiniteStageSearch

@[expose] public section


open CategoryTheory Limits Simplicial SSet
universe u
namespace NaturalCoherence
lemma finite_hom_of_finite (Y X : SSet.{u}) [Y.Finite] (hX : ∀ k, _root_.Finite (X.obj k)) :
    _root_.Finite (Y ⟶ X) := by
  let Φ : (Y ⟶ X) → ((x : Y.N) → X _⦋x.dim⦌) := fun f x => f.app _ x.simplex
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    ext k x
    induction k using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ k =>
    obtain ⟨m, θ, _, y, rfl⟩ := Y.exists_nonDegenerate x
    have := congrFun hfg (SSet.N.mk y.1 y.2)
    change f.app _ y.1 = g.app _ y.1 at this
    exact (NatTrans.naturality_apply f θ.op y.1).trans
      ((congrArg _ this).trans (NatTrans.naturality_apply g θ.op y.1).symm)
  exact Finite.of_injective Φ hΦ

lemma too_high {n : ℕ} {k : SimplexCategoryᵒᵖ} (h : k.unop.len < n)
    (i : Fin (n+2)) (s : (Δ[n+1] : SSet.{u}).obj k) : s ∈ (horn (n+1) i).obj k := by
  rw [mem_horn_iff]
  intro e
  let f : Option (Fin (k.unop.len+1)) → Fin (n+2) :=
    fun x => x.elim i (stdSimplex.asOrderHom s)
  have hs : Function.Surjective f := by
    intro j
    have a : j ∈ Set.range (stdSimplex.asOrderHom s) ∪ {i} := e.symm ▸ Set.mem_univ j
    rcases a with ⟨x,rfl⟩ | rfl
    · exact ⟨some x, rfl⟩
    · exact ⟨none,rfl⟩
  have := Fintype.card_le_of_surjective f hs
  simp only [Fintype.card_option, Fintype.card_fin] at this
  omega

namespace Free
lemma finite_bounded_new (S : Stage.{u}) (d : ℕ) (h : ∀ k, _root_.Finite (S.cur.obj k)) :
    _root_.Finite {a : S.New // a.val.n ≤ d} := by
  have : ∀ (n : Fin (d+1)) (i : Fin (n.val+2)),
      _root_.Finite ((Λ[n.val+1,i] : SSet.{u}) ⟶ S.cur) :=
    fun n i => finite_hom_of_finite _ _ h
  let T := Σ (n : Fin (d+1)) (i : Fin (n.val+2)), ((Λ[n.val+1,i] : SSet.{u}) ⟶ S.cur)
  let p : T → HornIn S.cur := fun a => ⟨a.1.val, a.2.1, a.2.2⟩
  let j : {a : S.New // a.val.n ≤ d} → T :=
    fun a => ⟨⟨_, Nat.lt_succ_of_le a.2⟩, a.1.1.i, a.1.1.map⟩
  exact Finite.of_injective j (fun a b e => Subtype.ext (Subtype.ext (congrArg p e)))

/-- A tag outside the attaching horn in degree d can only come from
a cell of dimension at most d+1. -/
theorem finite_stage (A : SSet.{u}) (h : ∀ k, _root_.Finite (A.obj k)) :
    ∀ m k, _root_.Finite ((X A m).obj k)
  | 0, k => h k
  | m+1, k => by
    let S := stage A m
    have ih : ∀ j, _root_.Finite (S.cur.obj j) := finite_stage A h m
    let hf := finite_bounded_new S k.unop.len ih
    let hk : _root_.Finite (S.cur.obj k) := ih k
    let ha : ∀ a : {a : S.New // a.val.n ≤ k.unop.len},
        _root_.Finite ((Δ[a.val.val.n+1] : SSet.{u}).obj k) := fun a => by
      induction k using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ k => infer_instance
    let Φ : S.cur.obj k ⊕ (Σ a : {a : S.New // a.val.n ≤ k.unop.len},
        (Δ[a.val.val.n+1] : SSet.{u}).obj k) → S.next.obj k :=
      Sum.elim (S.toNext.app k) (fun p => (S.cell p.1.val).app k p.2)
    have hs : _root_.Finite (Σ a : {a : S.New // a.val.n ≤ k.unop.len},
        (Δ[a.val.val.n+1] : SSet.{u}).obj k) := by infer_instance
    letI := Fintype.ofFinite (S.cur.obj k)
    letI := Fintype.ofFinite (Σ a : {a : S.New // a.val.n ≤ k.unop.len}, (Δ[a.val.val.n+1] : SSet.{u}).obj k)
    apply Finite.of_surjective Φ
    intro s
    rcases S.next_cases k s with ⟨t,rfl⟩ | ⟨a,y,rfl⟩
    · exact ⟨Sum.inl t,rfl⟩
    by_cases b : a.val.n ≤ k.unop.len
    · exact ⟨Sum.inr ⟨⟨a,b⟩,y⟩,rfl⟩
    let z : (Λ[a.val.n+1,a.val.i] : SSet.{u}).obj k :=
      ⟨y,too_high (Nat.lt_of_not_ge b) _ y⟩
    exact ⟨Sum.inl (a.val.map.app k z), congrArg (fun g => g.app k z) (S.horn_cell a).symm⟩

end Free
end NaturalCoherence
