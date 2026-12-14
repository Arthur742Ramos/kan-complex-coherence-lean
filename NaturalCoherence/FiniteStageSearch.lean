module

public import NaturalCoherence.Obstruction
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List

@[expose] public section


/-!
# Finite-stage search for natural fillers: enumeration and syntactic codes

The free chosen Kan complex `U F A` is the increasing union of the stages `Free.X A m`
(`Free.inclLE`, `Free.mono_inclLE`, `Free.mono_ιStage`, `Free.exists_stage_simplex`), and stage
`m + 1` consists of stage `m` together with the simplicial operators applied to the cells attached
along the new horns of stage `m` (`Free.stage_succ_cases`).  This file turns that description into
a search procedure for strictly natural fillers.

## 1. Finite-stage reduction

* `NatOp.exists_stage`, `NatOp.exists_stage_universal`, `NatOp.stage_unique`: a natural operation
  with finite output shape (`Δ[n]`, `∂Δ[n]`, horns, ...) is computed at a finite stage.
* `exists_naturalFiller_iff_exists_stage`: a uniform boundary `b` has a strictly natural filler
  iff some finite stage contains a filler (`IsStageFiller b m σ`);
  `IsStageFiller.mono`, `exists_stageFiller_mono`: the stages containing a filler form an upper
  set.
* `UniformBoundary.exists_stage`, `isStageFiller_iff_of_stage`,
  `exists_naturalFiller_iff_exists_stage_of_stage`: once `b` is presented at a stage `m₀`, the
  test at a stage `m ≥ m₀` is an equation between maps into the stage `X A m` itself.

## 2. Countable enumeration

For `A` degreewise countable: every stage and `U F A` are degreewise countable
(`Free.countable_stage`, `Free.countable_obj`), as are the horns to be filled at each stage
(`Free.countable_new`, `Free.countable_hornIn_stage`), the natural operations with finite output
shape (`NatOp.countable`), the natural fillers of `b` (`countable_naturalFiller`,
`countable_naturalFillers`, `countable_fiber`) and the uniform boundaries
(`countable_uniformBoundary`).  Hence there are enumerations
(`Free.exists_enumeration_obj`, `Free.exists_enumeration_stage`,
`Free.exists_enumeration_stages`) and the search is an unbounded search over an enumeration
(`exists_enumeration_search`).  The `_of_finite` versions specialize to finite `A` (standard
simplices, boundaries, horns, and the finite glued shapes).

## 3. Syntactic codes

`Code G` is an inductive type of formal expressions over a type `G` of generators, with
`DecidableEq` and `Encodable` instances whenever `G` has them (and `Countable` when `G` is
countable).  For a presentation `P` of `A` (`Presentation.all`, `Presentation.nonDegenerate`),

* `Presentation.eval P : Code P.G → Option (Σ k, (Free.obj A) _⦋k⦌)` is a partial evaluation;
* `Presentation.eval_surjective`: every simplex of `U F A` is the value of a code;
* `Presentation.inStage_iff_exists_code`: a simplex lies in stage `m` iff it is the value of a
  code of rank `≤ m` (`Presentation.exists_code_stage`, `Presentation.eval_inStage`);
* `Presentation.exists_naturalFiller_iff_exists_code`,
  `Presentation.exists_stageFiller_iff_exists_code`,
  `Presentation.exists_naturalFiller_iff_exists_nat`, `exists_naturalFiller_iff_exists_nat`:
  `b` has a strictly natural filler iff some code (equivalently: the decoding of some natural
  number) satisfies the filler test `Presentation.IsFillerCode`.

## What "effective" means here, and what is not claimed

"Effective" means exactly this: the candidates for a natural filler are the elements of an
explicitly given inductive type of finite syntactic expressions, carrying a derived
`Encodable` instance (`encode`/`decode` through `ℕ`, not marked `noncomputable`) and decidable *syntactic*
equality as soon as the generators do, and the existence of a natural filler is equivalent to the
success of the unbounded search `N = 0, 1, 2, ...` for a code passing the test `IsFillerCode`.
This is a semi-decision procedure **relative to an oracle** for that test.

Not claimed, and not proved:

* that `Presentation.eval` is computable: it is a `noncomputable` definition, whose `cell` clause
  uses classical choice to select the horn with the prescribed faces (well-formedness of a `cell`
  code, i.e. definedness, equal dimensions and compatibility of its faces, is not shown to be
  decidable);
* that equality of the values of two codes is decidable (the word problem of the free chosen Kan
  complex); in particular `eval` is far from injective, and neither `IsFillerCode` nor
  `IsStageFiller` is shown to be decidable;
* any decidability, or semi-decidability in the absolute sense, of the existence of a natural
  filler; nor any bound on the stage or on the rank of a filler code;
* part 2 is pure cardinality: the enumerations there are obtained from `Countable` by choice.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory

universe u

namespace NaturalCoherence

namespace Free

variable (A : SSet.{u})

/-! ### The stages form an increasing union -/

/-- The inclusion of stage `m` into a later stage `m'`. -/
noncomputable def inclLE {m m' : ℕ} (h : m ≤ m') : X A m ⟶ X A m' :=
  (diagram A).map (homOfLE h)

@[reassoc (attr := simp)]
lemma inclLE_ιStage {m m' : ℕ} (h : m ≤ m') : inclLE A h ≫ ιStage A m' = ιStage A m :=
  map_ιStage' A h

/-- The stage inclusions are monomorphisms: the stages form an increasing chain. -/
instance mono_inclLE {m m' : ℕ} (h : m ≤ m') : Mono (inclLE A h) :=
  diagram_map_mono A _

lemma inclLE_succ (m : ℕ) : inclLE A (Nat.le_succ m) = incl A m :=
  Functor.ofSequence_map_homOfLE_succ _ _

lemma inclLE_refl (m : ℕ) : inclLE A (le_refl m) = 𝟙 _ :=
  (diagram A).map_id m

@[reassoc]
lemma inclLE_trans {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    inclLE A h ≫ inclLE A h' = inclLE A (h.trans h') :=
  ((diagram A).map_comp (homOfLE h) (homOfLE h')).symm

/-- `ιStage` is injective on simplices. -/
lemma ιStage_app_injective (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((ιStage A m).app k) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_ιStage A m) k)

/-- `incl` is injective on simplices. -/
lemma incl_app_injective (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((incl A m).app k) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_incl A m) k)

/-- `inclLE` is injective on simplices. -/
lemma inclLE_app_injective {m m' : ℕ} (h : m ≤ m') (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclLE A h).app k) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_inclLE A h) k)

/-- Every simplex of `F A` lies in a finite stage. -/
lemma exists_stage_simplex (k : SimplexCategoryᵒᵖ) (s : (obj A).obj k) :
    ∃ (m : ℕ) (t : (X A m).obj k), (ιStage A m).app k t = s := by
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ k =>
  obtain ⟨m, g, hg⟩ := exists_factor A (yonedaEquiv.symm s)
  refine ⟨m, yonedaEquiv g, ?_⟩
  have := congrArg yonedaEquiv hg
  rwa [yonedaEquiv_comp, Equiv.apply_symm_apply] at this

/-- **Case analysis for the next stage.** Every simplex of the pushout `S.next` is either a
simplex of the current stage or a simplicial operator applied to one of the attached cells. -/
lemma Stage.next_cases (S : Stage.{u}) (k : SimplexCategoryᵒᵖ) (s : S.next.obj k) :
    (∃ t : S.cur.obj k, S.toNext.app k t = s) ∨
      ∃ (h : S.New) (y : (Δ[h.1.n + 1] : SSet.{u}).obj k), (S.cell h).app k y = s := by
  let T : S.next.Subcomplex :=
    Subcomplex.range S.toNext ⊔ ⨆ h : S.New, Subcomplex.range (S.cell h)
  have h₁ : Subcomplex.range S.toNext ≤ T := le_sup_left
  have h₂ : ∀ h : S.New, Subcomplex.range (S.cell h) ≤ T := fun h =>
    le_sup_of_le_right (le_iSup (fun h : S.New => Subcomplex.range (S.cell h)) h)
  let r : S.next ⟶ T := S.descNext (Subcomplex.lift S.toNext h₁)
    (fun h => Subcomplex.lift (S.cell h) (h₂ h)) (fun h => by
      rw [← cancel_mono T.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι, S.horn_cell])
  have hr : r ≫ T.ι = 𝟙 _ := by
    apply S.next_hom_ext
    · rw [Stage.toNext_descNext_assoc, Subcomplex.lift_ι, Category.comp_id]
    · intro h
      rw [Stage.cell_descNext_assoc, Subcomplex.lift_ι, Category.comp_id]
  have hs : s ∈ T.obj k := by
    have := congrArg (fun f => f.app k s) hr
    simp only [NatTrans.comp_app, NatTrans.id_app] at this
    change (r.app k s).1 = s at this
    rw [← this]
    exact (r.app k s).2
  simp only [T, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion,
    Subfunctor.range_obj, Set.mem_range] at hs
  exact hs

/-- Every simplex of stage `m + 1` is a simplex of stage `m` or an operator applied to a cell
attached along a new horn of stage `m`. -/
lemma stage_succ_cases (m : ℕ) (k : SimplexCategoryᵒᵖ) (s : (X A (m + 1)).obj k) :
    (∃ t : (X A m).obj k, (incl A m).app k t = s) ∨
      ∃ (h : (stage A m).New) (y : (Δ[h.1.n + 1] : SSet.{u}).obj k),
        (cellX A m h).app k y = s :=
  (stage A m).next_cases k s

end Free

open Free

variable {A : SSet.{u}}

/-! ### 1. Finite-stage reduction -/

/-- Every natural operation with finite output shape is computed at a finite stage: it is the
image of a map `g : S ⟶ X A m` into the `m`-th stage under the stage maps `extStage K x m` of the
strict extensions. -/
theorem NatOp.exists_stage {S : SSet.{u}} [S.Finite] (φ : NatOp A S) :
    ∃ (m : ℕ) (g : S ⟶ Free.X A m), ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
      φ.op K x = g ≫ extStage K x m := by
  obtain ⟨m, g, hg⟩ := Free.exists_factor A (NatOp.equiv A S φ)
  refine ⟨m, g, fun K x => ?_⟩
  rw [NatOp.op_eq, show φ.op (free A) (unit A) = g ≫ ιStage A m from hg.symm, Category.assoc]
  congr 1
  exact Free.ιStage_descStages A _ (incl_extStage K x) m

/-- The universal value of a natural operation with finite output shape factors through a finite
stage of the free chosen Kan complex. -/
theorem NatOp.exists_stage_universal {S : SSet.{u}} [S.Finite] (φ : NatOp A S) :
    ∃ (m : ℕ) (g : S ⟶ Free.X A m), g ≫ ιStage A m = φ.op (free A) (unit A) :=
  Free.exists_factor A (NatOp.equiv A S φ)

/-- The factorization of a natural operation through a given stage is unique. -/
theorem NatOp.stage_unique {S : SSet.{u}} (φ : NatOp A S) (m : ℕ) {g g' : S ⟶ Free.X A m}
    (hg : g ≫ ιStage A m = φ.op (free A) (unit A))
    (hg' : g' ≫ ιStage A m = φ.op (free A) (unit A)) : g = g' :=
  (cancel_mono (ιStage A m)).1 (hg.trans hg'.symm)

variable {n : ℕ}

/-- A *stage-`m` filler* of a uniform boundary `b`: an `n`-simplex of the `m`-th stage whose
boundary, read in `U F A`, is `b`. -/
def IsStageFiller (b : UniformBoundary A n) (m : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m) : Prop :=
  ∂Δ[n].ι ≫ σ ≫ ιStage A m = b

/-- **Monotonicity.** A stage-`m` filler gives a filler at every later stage. -/
lemma IsStageFiller.mono {b : UniformBoundary A n} {m m' : ℕ} {σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m}
    (hσ : IsStageFiller b m σ) (h : m ≤ m') : IsStageFiller b m' (σ ≫ inclLE A h) := by
  unfold IsStageFiller at hσ ⊢
  rw [Category.assoc, inclLE_ιStage, hσ]

/-- **Finite-stage reduction.** A uniform boundary has a strictly natural filler iff a filler is
found at some finite stage of the free chosen Kan complex. -/
theorem exists_naturalFiller_iff_exists_stage (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔
      ∃ (m : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m), IsStageFiller b m σ := by
  rw [exists_naturalFiller_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨m, g, hg⟩ := Free.exists_factor A σ
    exact ⟨m, g, by unfold IsStageFiller; rw [hg, hσ]⟩
  · rintro ⟨m, σ, hσ⟩
    exact ⟨σ ≫ ιStage A m, hσ⟩

/-- The search is upward closed in the stage: the set of stages containing a filler is an upper
set. -/
theorem exists_stageFiller_mono (b : UniformBoundary A n) {m m' : ℕ} (h : m ≤ m')
    (hm : ∃ σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m, IsStageFiller b m σ) :
    ∃ σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m', IsStageFiller b m' σ := by
  obtain ⟨σ, hσ⟩ := hm
  exact ⟨_, hσ.mono h⟩

/-- Every uniform boundary lives at a finite stage. -/
theorem UniformBoundary.exists_stage (b : UniformBoundary A n) :
    ∃ (m₀ : ℕ) (b₀ : (∂Δ[n] : SSet.{u}) ⟶ Free.X A m₀), b₀ ≫ ιStage A m₀ = b :=
  Free.exists_factor A b

/-- Once the boundary is presented at stage `m₀`, the filler test at a later stage `m` is an
equation *inside the stage* `X A m` (no reference to the colimit). -/
theorem isStageFiller_iff_of_stage {b : UniformBoundary A n} {m₀ : ℕ}
    {b₀ : (∂Δ[n] : SSet.{u}) ⟶ Free.X A m₀} (hb : b₀ ≫ ιStage A m₀ = b) {m : ℕ} (h : m₀ ≤ m)
    (σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m) :
    IsStageFiller b m σ ↔ ∂Δ[n].ι ≫ σ = b₀ ≫ inclLE A h := by
  unfold IsStageFiller
  rw [← cancel_mono (ιStage A m), Category.assoc, Category.assoc, inclLE_ιStage, hb]

/-- **Finite-stage reduction, intrinsic form.** With the boundary presented at stage `m₀`, a
strictly natural filler exists iff at some stage `m ≥ m₀` the boundary extends to an `n`-simplex
of that stage. -/
theorem exists_naturalFiller_iff_exists_stage_of_stage {b : UniformBoundary A n} {m₀ : ℕ}
    {b₀ : (∂Δ[n] : SSet.{u}) ⟶ Free.X A m₀} (hb : b₀ ≫ ιStage A m₀ = b) :
    (∃ ω, IsNaturalFiller b ω) ↔
      ∃ (m : ℕ) (h : m₀ ≤ m) (σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m),
        ∂Δ[n].ι ≫ σ = b₀ ≫ inclLE A h := by
  rw [exists_naturalFiller_iff_exists_stage]
  constructor
  · rintro ⟨m, σ, hσ⟩
    refine ⟨max m₀ m, le_max_left _ _, σ ≫ inclLE A (le_max_right _ _), ?_⟩
    exact (isStageFiller_iff_of_stage hb _ _).1 (hσ.mono _)
  · rintro ⟨m, h, σ, hσ⟩
    exact ⟨m, σ, (isStageFiller_iff_of_stage hb h σ).2 hσ⟩

/-! ### 2. Countable enumeration -/

/-- Maps from a finite simplicial set to a degreewise countable one form a countable set. -/
lemma countable_hom_of_finite (Y X : SSet.{u}) [Y.Finite] (hX : ∀ k, Countable (X.obj k)) :
    Countable (Y ⟶ X) := by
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
  exact hΦ.countable

/-- The horns of a degreewise countable simplicial set form a countable set. -/
lemma countable_hornIn (X : SSet.{u}) (hX : ∀ k, Countable (X.obj k)) : Countable (HornIn X) := by
  have : ∀ (n : ℕ) (i : Fin (n + 2)), Countable ((Λ[n + 1, i] : SSet.{u}) ⟶ X) :=
    fun n i => countable_hom_of_finite _ X hX
  let Φ : HornIn X → Σ (n : ℕ) (i : Fin (n + 2)), ((Λ[n + 1, i] : SSet.{u}) ⟶ X) :=
    fun h => ⟨h.n, h.i, h.map⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨n, i, f⟩ ⟨n', i', f'⟩ h
    simp only [Φ, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
    obtain rfl := eq_of_heq h
    rfl
  exact hΦ.countable

variable (A)

/-- **Every stage of the free chosen Kan complex on a degreewise countable simplicial set is
degreewise countable.** -/
theorem Free.countable_stage (hA : ∀ k, Countable (A.obj k)) :
    ∀ (m : ℕ) (k : SimplexCategoryᵒᵖ), Countable ((Free.X A m).obj k)
  | 0, k => hA k
  | m + 1, k => by
    have ih := Free.countable_stage hA m
    have : Countable (HornIn (Free.X A m)) := countable_hornIn _ ih
    have := ih k
    let Φ : (Free.X A m).obj k ⊕ (Σ h : (Free.stage A m).New, (Δ[h.1.n + 1] : SSet.{u}).obj k) →
        (Free.X A (m + 1)).obj k :=
      Sum.elim ((Free.incl A m).app k) (fun p => (Free.cellX A m p.1).app k p.2)
    have hΦ : Function.Surjective Φ := by
      intro s
      rcases Free.stage_succ_cases A m k s with ⟨t, rfl⟩ | ⟨h, y, rfl⟩
      · exact ⟨Sum.inl t, rfl⟩
      · exact ⟨Sum.inr ⟨h, y⟩, rfl⟩
    exact hΦ.countable

/-- The set of horns to be filled at stage `m` (the new horns) is countable. -/
theorem Free.countable_new (hA : ∀ k, Countable (A.obj k)) (m : ℕ) :
    Countable (Free.stage A m).New := by
  have : Countable (HornIn (Free.X A m)) := countable_hornIn _ (Free.countable_stage A hA m)
  infer_instance

/-- All horns of stage `m` form a countable set. -/
theorem Free.countable_hornIn_stage (hA : ∀ k, Countable (A.obj k)) (m : ℕ) :
    Countable (HornIn (Free.X A m)) :=
  countable_hornIn _ (Free.countable_stage A hA m)

/-- **The free chosen Kan complex on a degreewise countable simplicial set is degreewise
countable.** -/
theorem Free.countable_obj (hA : ∀ k, Countable (A.obj k)) (k : SimplexCategoryᵒᵖ) :
    Countable ((Free.obj A).obj k) := by
  have := fun m => Free.countable_stage A hA m k
  let Φ : (Σ m : ℕ, (Free.X A m).obj k) → (Free.obj A).obj k := fun p => (ιStage A p.1).app k p.2
  have hΦ : Function.Surjective Φ := fun s => by
    obtain ⟨m, t, ht⟩ := Free.exists_stage_simplex A k s
    exact ⟨⟨m, t⟩, ht⟩
  exact hΦ.countable

/-- Natural operations with a finite output shape on a degreewise countable input shape form a
countable set. -/
theorem NatOp.countable (hA : ∀ k, Countable (A.obj k)) (S : SSet.{u}) [S.Finite] :
    Countable (NatOp A S) := by
  have : Countable (S ⟶ (free A).X) := countable_hom_of_finite _ _ (Free.countable_obj A hA)
  exact (NatOp.equiv A S).injective.countable

variable {A}

/-- The strictly natural fillers of a uniform boundary on a degreewise countable input shape form
a countable set. -/
theorem countable_naturalFiller (hA : ∀ k, Countable (A.obj k)) (b : UniformBoundary A n) :
    Countable { ω : NatOp A (Δ[n] : SSet.{u}) // IsNaturalFiller b ω } := by
  have := NatOp.countable A hA (Δ[n] : SSet.{u})
  infer_instance

/-- Each set of simplices of the simplicial set of natural fillers is countable. -/
theorem countable_naturalFillers (hA : ∀ k, Countable (A.obj k)) (b : UniformBoundary A n)
    (m : ℕ) : Countable (NaturalFillers b m) := by
  have : Countable ((Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ (free A).X) :=
    countable_hom_of_finite _ _ (Free.countable_obj A hA)
  have : Countable (FiberSimplex b m) := by unfold FiberSimplex; infer_instance
  exact (naturalFillersEquiv b m).injective.countable

/-- The strict fiber of natural fillers is degreewise countable. -/
theorem countable_fiber (hA : ∀ k, Countable (A.obj k)) (b : UniformBoundary A n) (m : ℕ) :
    Countable ((fiber b) _⦋m⦌) := by
  have := countable_naturalFillers hA b m
  exact ((fiberSimplexEquiv b m).trans (naturalFillersEquiv b m).symm).injective.countable

/-- Uniform boundaries on a degreewise countable input shape form a countable set. -/
theorem countable_uniformBoundary (hA : ∀ k, Countable (A.obj k)) (n : ℕ) :
    Countable (UniformBoundary A n) :=
  countable_hom_of_finite _ _ (Free.countable_obj A hA)

variable (A)

/-- **Enumeration of the simplices of `U F A`.** -/
theorem Free.exists_enumeration_obj (hA : ∀ k, Countable (A.obj k)) (n : ℕ) :
    ∃ e : ℕ → Option ((Free.obj A) _⦋n⦌), ∀ s, ∃ i, e i = some s := by
  have := Free.countable_obj A hA (Opposite.op ⦋n⦌)
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ((Free.obj A) _⦋n⦌))
  exact ⟨e, fun s => he _⟩

/-- **Stage-wise enumeration of the simplices.** -/
theorem Free.exists_enumeration_stage (hA : ∀ k, Countable (A.obj k)) (m n : ℕ) :
    ∃ e : ℕ → Option ((Free.X A m) _⦋n⦌), ∀ s, ∃ i, e i = some s := by
  have := Free.countable_stage A hA m (Opposite.op ⦋n⦌)
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ((Free.X A m) _⦋n⦌))
  exact ⟨e, fun s => he _⟩

/-- **A single enumeration exhausting the stages**: `e m i` enumerates the `n`-simplices of stage
`m`, and every `n`-simplex of `U F A` is `ιStage m (e m i)` for some `m`, `i`. -/
theorem Free.exists_enumeration_stages (hA : ∀ k, Countable (A.obj k)) (n : ℕ) :
    ∃ e : ∀ m : ℕ, ℕ → Option ((Free.X A m) _⦋n⦌),
      (∀ m s, ∃ i, e m i = some s) ∧
      ∀ s : (Free.obj A) _⦋n⦌, ∃ m i t, e m i = some t ∧ (ιStage A m).app _ t = s := by
  choose e he using fun m => Free.exists_enumeration_stage A hA m n
  refine ⟨e, he, fun s => ?_⟩
  obtain ⟨m, t, ht⟩ := Free.exists_stage_simplex A _ s
  obtain ⟨i, hi⟩ := he m t
  exact ⟨m, i, t, hi, ht⟩

variable {A}

/-- **Unbounded search over an enumeration.** For a degreewise countable input shape there is an
enumeration `e` of candidate `n`-simplices of `U F A` such that a uniform boundary `b` has a
strictly natural filler iff some `e i` is a simplex with boundary `b`. -/
theorem exists_enumeration_search (hA : ∀ k, Countable (A.obj k)) (n : ℕ) :
    ∃ e : ℕ → Option ((Free.obj A) _⦋n⦌), ∀ b : UniformBoundary A n,
      (∃ ω, IsNaturalFiller b ω) ↔
        ∃ (i : ℕ) (s : (Free.obj A) _⦋n⦌), e i = some s ∧ ∂Δ[n].ι ≫ yonedaEquiv.symm s = b := by
  obtain ⟨e, he⟩ := Free.exists_enumeration_obj A hA n
  refine ⟨e, fun b => ?_⟩
  rw [exists_naturalFiller_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨i, hi⟩ := he (yonedaEquiv σ)
    exact ⟨i, _, hi, by rw [Equiv.symm_apply_apply, hσ]⟩
  · rintro ⟨i, s, _, hs⟩
    exact ⟨_, hs⟩

/-! #### Finite input shapes -/

/-- A finite simplicial set is degreewise countable. -/
lemma countable_of_finite (A : SSet.{u}) [A.Finite] (k : SimplexCategoryᵒᵖ) :
    Countable (A.obj k) := inferInstance

/-- For a finite input shape, every stage is degreewise countable. -/
theorem Free.countable_stage_of_finite (A : SSet.{u}) [A.Finite] (m : ℕ)
    (k : SimplexCategoryᵒᵖ) : Countable ((Free.X A m).obj k) :=
  Free.countable_stage A (countable_of_finite A) m k

/-- For a finite input shape, `U F A` is degreewise countable. -/
theorem Free.countable_obj_of_finite (A : SSet.{u}) [A.Finite] (k : SimplexCategoryᵒᵖ) :
    Countable ((Free.obj A).obj k) :=
  Free.countable_obj A (countable_of_finite A) k

/-- For finite input and output shapes, natural operations form a countable set. -/
theorem NatOp.countable_of_finite (A S : SSet.{u}) [A.Finite] [S.Finite] :
    Countable (NatOp A S) :=
  NatOp.countable A (NaturalCoherence.countable_of_finite A) S

/-- For a finite input shape there is an enumeration of the `n`-simplices of `U F A`. -/
theorem Free.exists_enumeration_obj_of_finite (A : SSet.{u}) [A.Finite] (n : ℕ) :
    ∃ e : ℕ → Option ((Free.obj A) _⦋n⦌), ∀ s, ∃ i, e i = some s :=
  Free.exists_enumeration_obj A (countable_of_finite A) n

/-- For a finite input shape, the search for a natural filler is an unbounded search over an
enumeration. -/
theorem exists_enumeration_search_of_finite (A : SSet.{u}) [A.Finite] (n : ℕ) :
    ∃ e : ℕ → Option ((Free.obj A) _⦋n⦌), ∀ b : UniformBoundary A n,
      (∃ ω, IsNaturalFiller b ω) ↔
        ∃ (i : ℕ) (s : (Free.obj A) _⦋n⦌), e i = some s ∧ ∂Δ[n].ι ≫ yonedaEquiv.symm s = b :=
  exists_enumeration_search (countable_of_finite A) n

/-- The standard simplices, their boundaries and their horns are covered. -/
example (k : ℕ) : ∀ j, Countable ((Free.obj (Δ[k] : SSet.{u})).obj j) :=
  Free.countable_obj_of_finite _

example (k : ℕ) : ∀ j, Countable ((Free.obj (∂Δ[k] : SSet.{u})).obj j) :=
  Free.countable_obj_of_finite _

example (k : ℕ) (i : Fin (k + 1)) : ∀ j, Countable ((Free.obj (Λ[k, i] : SSet.{u})).obj j) :=
  Free.countable_obj_of_finite _

/-! ### 3. Syntactic codes -/

universe v

/-- Formal expressions for simplices of the free chosen Kan complex over a set `G` of generators.

* `gen g`: the generator `g` (a simplex of `A`, via the unit);
* `app m θ c`: the simplicial operator `⦋m⦌ ⟶ ⦋k⦌` encoded by the list `θ` (see `Code.opHom`),
  applied to the value of `c` (of dimension `k`);
* `cell n i faces`: the simplex attached as the chosen filler of the horn `Λ[n + 1, i] ⟶ U F A`
  whose faces `d_j`, `j ≠ i`, in increasing order of `j`, are the values of the `n + 1` codes
  listed in `faces`;
* `nil`, `cons`: lists of codes (used only for the `faces` argument of `cell`; they have no value
  as simplices). -/
inductive Code (G : Type v) : Type v
  | gen (g : G) : Code G
  | app (m : ℕ) (θ : List ℕ) (c : Code G) : Code G
  | cell (n i : ℕ) (faces : Code G) : Code G
  | nil : Code G
  | cons (c cs : Code G) : Code G
  deriving DecidableEq

/- Postfix serialization. Decoding a complete tree pushes it over any prior stack.
   Malformed inputs may decode to none. The left inverse is all Encodable needs. -/
namespace Code
variable {G : Type v}
abbrev Token (G : Type v) := G ⊕ (ℕ × List ℕ) ⊕ (ℕ × ℕ) ⊕ Bool
def tokens : Code G → List (Token G)
  | gen g => [.inl g]
  | app m θ c => tokens c ++ [.inr (.inl (m,θ))]
  | cell n i c => tokens c ++ [.inr (.inr (.inl (n,i)))]
  | nil => [.inr (.inr (.inr false))]
  | cons a b => tokens a ++ tokens b ++ [.inr (.inr (.inr true))]

def pushToken : List (Code G) → Token G → List (Code G)
  | s, .inl g => gen g :: s
  | c :: s, .inr (.inl (m,θ)) => app m θ c :: s
  | c :: s, .inr (.inr (.inl (n,i))) => cell n i c :: s
  | s, .inr (.inr (.inr false)) => nil :: s
  | b :: a :: s, .inr (.inr (.inr true)) => cons a b :: s
  | _, _ => []

lemma stack (c : Code G) (s : List (Code G)) : (tokens c).foldl pushToken s = c :: s := by
  induction c generalizing s <;> simp_all [tokens, List.foldl_append, pushToken]

instance [Encodable G] : Encodable (Code G) :=
  Encodable.ofLeftInjection tokens (fun xs => (xs.foldl pushToken []).head?)
    (fun c => by rw [stack]; rfl)
end Code


namespace Code

variable {G : Type v}

/-- Codes over a countable set of generators form a countable set. -/
instance [Countable G] : Countable (Code G) := by
  have := Encodable.ofCountable G
  infer_instance

/-- The rank of a code: the nesting depth of `cell`, i.e. the stage of the free construction at
which its value appears. -/
def rank : Code G → ℕ
  | gen _ => 0
  | app _ _ c => rank c
  | cell _ _ fs => rank fs + 1
  | nil => 0
  | cons c cs => max (rank c) (rank cs)

/-- The code of a list of codes. -/
def ofList : List (Code G) → Code G
  | [] => nil
  | c :: cs => cons c (ofList cs)

lemma rank_ofList_le {l : List (Code G)} {m : ℕ} (h : ∀ c ∈ l, rank c ≤ m) :
    rank (ofList l) ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    exact max_le (h c (List.mem_cons_self ..)) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-! #### Simplicial operators as lists of natural numbers -/

/-- The monotone map `Fin (m + 1) → Fin (k + 1)` encoded by a list `θ` of natural numbers:
`j ↦ min k (max_{i ≤ j} θ[i])` (missing entries read as `0`).  Every list encodes a monotone
map, and every monotone map is encoded by the list of its values. -/
def opFun (θ : List ℕ) (m k : ℕ) : Fin (m + 1) →o Fin (k + 1) where
  toFun j := ⟨min k ((Finset.range (j + 1)).sup fun i => θ.getD i 0),
    Nat.lt_succ_of_le (min_le_left _ _)⟩
  monotone' j j' h := by
    refine Fin.mk_le_mk.2 (min_le_min le_rfl (Finset.sup_mono ?_))
    exact Finset.range_mono (Nat.succ_le_succ h)

/-- The simplicial operator encoded by a list of natural numbers. -/
def opHom (θ : List ℕ) (m k : ℕ) : ⦋m⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk (opFun θ m k)

/-- The list of values of a simplicial operator. -/
def opCode {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) : List ℕ :=
  List.ofFn fun j : Fin (m + 1) => (f.toOrderHom j : ℕ)

lemma opHom_opCode {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) : opHom (opCode f) m k = f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  change min k ((Finset.range (j + 1)).sup fun i => (opCode f).getD i 0) = (f.toOrderHom j : ℕ)
  have hget : ∀ (i : ℕ) (hi : i < m + 1), (opCode f).getD i 0 = (f.toOrderHom ⟨i, hi⟩ : ℕ) := by
    intro i hi
    unfold opCode
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]
  have hsup : ((Finset.range (j + 1)).sup fun i => (opCode f).getD i 0) =
      (f.toOrderHom j : ℕ) := by
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hi' : i < m + 1 := lt_of_le_of_lt hij j.2
      rw [hget i hi']
      exact Fin.le_def.1 (f.toOrderHom.monotone (show (⟨i, hi'⟩ : Fin (m + 1)) ≤ j from hij))
    · have h := Finset.le_sup (f := fun i => (opCode f).getD i 0)
        (Finset.mem_range.2 (Nat.lt_succ_self (j : ℕ)))
      rwa [hget j j.2] at h
  rw [hsup]
  exact min_eq_right (Nat.lt_succ_iff.1 (f.toOrderHom j).2)

/-- Every simplicial operator is encoded by a list. -/
lemma opHom_surjective (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) : ∃ θ : List ℕ, opHom θ m k = f :=
  ⟨_, opHom_opCode f⟩

end Code

/-- A presentation of a simplicial set by generators: a family of simplices such that every
simplex is a simplicial operator applied to one of them. -/
structure Presentation (A : SSet.{u}) : Type (max u (v + 1)) where
  /-- The type of generators. -/
  G : Type v
  /-- The dimension of a generator. -/
  dim : G → ℕ
  /-- The simplex named by a generator. -/
  simplex : ∀ g, A _⦋dim g⦌
  /-- The generators generate. -/
  generates : ∀ (k : ℕ) (s : A _⦋k⦌), ∃ (g : G) (θ : ⦋k⦌ ⟶ ⦋dim g⦌), A.map θ.op (simplex g) = s

/-- The presentation by all simplices. -/
def Presentation.all (A : SSet.{u}) : Presentation.{u, u} A where
  G := Σ k : ℕ, A _⦋k⦌
  dim g := g.1
  simplex g := g.2
  generates k s := ⟨⟨k, s⟩, 𝟙 _, by simp⟩

/-- The presentation by the nondegenerate simplices (a finite set of generators when `A` is
finite). -/
def Presentation.nonDegenerate (A : SSet.{u}) : Presentation.{u, u} A where
  G := A.N
  dim g := g.dim
  simplex g := g.simplex
  generates k s := by
    obtain ⟨m, θ, _, y, rfl⟩ := A.exists_nonDegenerate s
    exact ⟨SSet.N.mk y.1 y.2, θ, rfl⟩

instance (A : SSet.{u}) [A.Finite] : Finite (Presentation.nonDegenerate A).G :=
  inferInstanceAs (Finite A.N)

/-- The simplices of `U F A`, of all dimensions. -/
abbrev FreeSimplex (A : SSet.{u}) : Type u := Σ k : ℕ, (Free.obj A) _⦋k⦌

variable (A) in
/-- The horn `h` has the listed faces: `fl` has length `n + 1` and its `j`-th entry is the face
`d_{δ_i j}` of `h` (`δ_i j` the `j`-th element of `Fin (n + 2)` other than `i`). -/
def IsHornWithFaces (n : ℕ) (i : Fin (n + 2)) (h : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.obj A)
    (fl : List (Option (FreeSimplex A))) : Prop :=
  fl.length = n + 1 ∧ ∀ j : Fin (n + 1), fl[(j : ℕ)]? =
    some (some ⟨n, yonedaEquiv (horn.ι i (i.succAbove j) (Fin.succAbove_ne i j) ≫ h)⟩)

/-- A horn is determined by its list of faces. -/
lemma IsHornWithFaces.unique {n : ℕ} {i : Fin (n + 2)}
    {h h' : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.obj A} {fl : List (Option (FreeSimplex A))}
    (hf : IsHornWithFaces A n i h fl) (hf' : IsHornWithFaces A n i h' fl) : h = h' := by
  apply horn.hom_ext'
  intro j hj
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  have := (hf.2 j).symm.trans (hf'.2 j)
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact yonedaEquiv.injective this

variable (A) in
/-- The value of `cell n i faces`, given the values `fl` of the listed faces: the chosen filler
of the (unique) horn `Λ[n + 1, i] ⟶ U F A` with these faces, if there is one. -/
noncomputable def cellValue (n i : ℕ) (fl : List (Option (FreeSimplex A))) :
    Option (FreeSimplex A) :=
  open Classical in
  if H : ∃ s : (Free.obj A) _⦋n + 1⦌, ∃ (hi : i < n + 2)
      (h : (Λ[n + 1, ⟨i, hi⟩] : SSet.{u}) ⟶ Free.obj A),
      IsHornWithFaces A n ⟨i, hi⟩ h fl ∧ yonedaEquiv (Free.fill A h) = s
  then some ⟨n + 1, H.choose⟩ else none

lemma cellValue_eq {n i : ℕ} (hi : i < n + 2) (h : (Λ[n + 1, ⟨i, hi⟩] : SSet.{u}) ⟶ Free.obj A)
    {fl : List (Option (FreeSimplex A))} (hf : IsHornWithFaces A n ⟨i, hi⟩ h fl) :
    cellValue A n i fl = some ⟨n + 1, yonedaEquiv (Free.fill A h)⟩ := by
  have H : ∃ s : (Free.obj A) _⦋n + 1⦌, ∃ (hi : i < n + 2)
      (h : (Λ[n + 1, ⟨i, hi⟩] : SSet.{u}) ⟶ Free.obj A),
      IsHornWithFaces A n ⟨i, hi⟩ h fl ∧ yonedaEquiv (Free.fill A h) = s := ⟨_, hi, h, hf, rfl⟩
  unfold cellValue
  rw [dite_eq_left H]
  obtain ⟨_, h', hf', hs⟩ := H.choose_spec
  rw [← hs, hf'.unique hf]

lemma cellValue_eq_some {n i : ℕ} {fl : List (Option (FreeSimplex A))} {v : FreeSimplex A}
    (hv : cellValue A n i fl = some v) :
    ∃ (hi : i < n + 2) (h : (Λ[n + 1, ⟨i, hi⟩] : SSet.{u}) ⟶ Free.obj A),
      IsHornWithFaces A n ⟨i, hi⟩ h fl ∧ v = ⟨n + 1, yonedaEquiv (Free.fill A h)⟩ := by
  unfold cellValue at hv
  split_ifs at hv with H
  obtain ⟨hi, h, hf, hs⟩ := H.choose_spec
  refine ⟨hi, h, hf, ?_⟩
  rw [hs]
  exact (Option.some.inj hv).symm

namespace Presentation

variable (P : Presentation.{u, v} A)

mutual
/-- **Evaluation of codes** (partial, noncomputable): the simplex of `U F A` denoted by a code.
Ill-formed codes (list codes, cells whose faces are undefined, of the wrong dimension, or
incompatible) have no value. -/
noncomputable def eval : Code P.G → Option (FreeSimplex A)
  | .gen g => some ⟨P.dim g, (unit A).app _ (P.simplex g)⟩
  | .app m θ c => (eval c).map fun s => ⟨m, (Free.obj A).map (Code.opHom θ m s.1).op s.2⟩
  | .cell n i fs => cellValue A n i (evalList fs)
  | .nil => none
  | .cons _ _ => none
/-- Evaluation of a list code: the list of values of its entries. -/
noncomputable def evalList : Code P.G → List (Option (FreeSimplex A))
  | .gen _ => []
  | .app _ _ _ => []
  | .cell _ _ _ => []
  | .nil => []
  | .cons c cs => eval c :: evalList cs
end

lemma evalList_ofList (l : List (Code P.G)) : P.evalList (Code.ofList l) = l.map P.eval := by
  induction l with
  | nil => simp [Code.ofList, evalList]
  | cons c cs ih => simp [Code.ofList, evalList, ih]

/-- An `k`-simplex of `U F A` lies in stage `m`. -/
def InStage (A : SSet.{u}) (m k : ℕ) (s : (Free.obj A) _⦋k⦌) : Prop :=
  ∃ t : (Free.X A m) _⦋k⦌, (ιStage A m).app _ t = s

lemma InStage.mono {m m' k : ℕ} {s : (Free.obj A) _⦋k⦌} (h : InStage A m k s) (hm : m ≤ m') :
    InStage A m' k s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨(inclLE A hm).app _ t, ?_⟩
  rw [← NatTrans.comp_app_apply, inclLE_ιStage]

lemma InStage.map {m k k' : ℕ} {s : (Free.obj A) _⦋k⦌} (h : InStage A m k s) (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    InStage A m k' ((Free.obj A).map θ.op s) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨(Free.X A m).map θ.op t, NatTrans.naturality_apply _ _ _⟩

end Presentation

/-- A horn of `U F A` all of whose faces lie in stage `m` factors through stage `m`. -/
lemma horn_factor_of_faces {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.obj A)
    (m : ℕ) (hf : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      Presentation.InStage A m n (yonedaEquiv (horn.ι i j hj ≫ h))) :
    ∃ g : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.X A m, g ≫ ιStage A m = h := by
  choose t ht using hf
  let f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), (Δ[n] : SSet.{u}) ⟶ Free.X A m :=
    fun j hj => yonedaEquiv.symm (t j hj)
  have hfι : ∀ j hj, f j hj ≫ ιStage A m = horn.ι i j hj ≫ h := fun j hj => by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ht j hj
  have hcomp : horn.IsCompatible f := by
    have h₀ := horn.IsCompatible.of_hom h
    obtain _ | n := n
    · simp
    · rw [horn.isCompatible_iff] at h₀ ⊢
      intro j k hj hk hjk
      rw [← cancel_mono (ιStage A m), Category.assoc, Category.assoc, hfι, hfι]
      exact h₀ j k hj hk hjk
  obtain ⟨φ, hφ⟩ := hcomp.exists_desc
  refine ⟨φ, horn.hom_ext' fun j hj => ?_⟩
  rw [← Category.assoc, hφ, hfι]

/-- The chosen filler of a horn that factors through stage `m` lies in stage `m + 1`. -/
lemma fill_inStage {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.obj A)
    (m : ℕ) (g : (Λ[n + 1, i] : SSet.{u}) ⟶ Free.X A m) (hg : g ≫ ιStage A m = h) :
    Presentation.InStage A (m + 1) (n + 1) (yonedaEquiv (Free.fill A h)) := by
  have hle : (Free.least A h).m ≤ m :=
    not_lt.1 fun hlt => (Free.least A h).least m hlt ⟨g, hg⟩
  have : Presentation.InStage A ((Free.least A h).m + 1) (n + 1) (yonedaEquiv (Free.fill A h)) :=
    ⟨yonedaEquiv (Free.cellX A (Free.least A h).m (Free.leastNew A h)), rfl⟩
  exact this.mono (Nat.succ_le_succ hle)

namespace Presentation

variable (P : Presentation.{u, v} A)

/-- **Soundness of the rank.** The value of a code of rank `≤ m` lies in stage `m`. -/
theorem eval_inStage_aux (c : Code P.G) :
    (∀ (m k : ℕ) (s : (Free.obj A) _⦋k⦌), c.rank ≤ m → P.eval c = some ⟨k, s⟩ →
        InStage A m k s) ∧
    (∀ (m : ℕ), c.rank ≤ m → ∀ o ∈ P.evalList c, ∀ (k : ℕ) (s : (Free.obj A) _⦋k⦌),
        o = some ⟨k, s⟩ → InStage A m k s) := by
  induction c with
  | gen g =>
    refine ⟨fun m k s _ hs => ?_, fun m _ o ho => by simp [evalList] at ho⟩
    simp only [eval, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, hs⟩ := hs
    obtain rfl := eq_of_heq hs
    exact InStage.mono (m := 0) ⟨(P.simplex g : (Free.X A 0) _⦋P.dim g⦌), rfl⟩ (Nat.zero_le m)
  | app m' θ c ih =>
    refine ⟨fun m k s hm hs => ?_, fun m _ o ho => by simp [evalList] at ho⟩
    rw [eval] at hs
    cases hc : P.eval c with
    | none => rw [hc] at hs; simp at hs
    | some v =>
      obtain ⟨k', s'⟩ := v
      rw [hc] at hs
      simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain rfl := eq_of_heq hs
      exact (ih.1 m k' s' hm hc).map _
  | cell n i fs ih =>
    refine ⟨fun m k s hm hs => ?_, fun m _ o ho => by simp [evalList] at ho⟩
    rw [eval] at hs
    obtain ⟨hi, h, hf, hv⟩ := cellValue_eq_some hs
    simp only [Sigma.mk.injEq] at hv
    obtain ⟨rfl, hv⟩ := hv
    obtain rfl := eq_of_heq hv
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [Code.rank] at hm; omega⟩
    have hm' : fs.rank ≤ m := by simp only [Code.rank] at hm; omega
    obtain ⟨g, hg⟩ := horn_factor_of_faces h m (fun j hj => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      exact ih.2 m hm' _ (List.mem_of_getElem? (hf.2 j)) _ _ rfl)
    exact fill_inStage h m g hg
  | nil =>
    exact ⟨fun m k s _ hs => by simp [eval] at hs, fun m _ o ho => by simp [evalList] at ho⟩
  | cons c cs ihc ihcs =>
    refine ⟨fun m k s _ hs => by simp [eval] at hs, fun m hm o ho k s hs => ?_⟩
    simp only [Code.rank, max_le_iff] at hm
    simp only [evalList, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ihc.1 m k s hm.1 hs
    · exact ihcs.2 m hm.2 o ho k s hs

/-- **Soundness of the rank.** The value of a code of rank `≤ m` lies in stage `m`. -/
theorem eval_inStage {c : Code P.G} {m k : ℕ} {s : (Free.obj A) _⦋k⦌} (hc : c.rank ≤ m)
    (hs : P.eval c = some ⟨k, s⟩) : InStage A m k s :=
  (P.eval_inStage_aux c).1 m k s hc hs

/-- **Completeness of the rank.** Every simplex of stage `m` is the value of a code of rank
`≤ m`. -/
theorem exists_code_stage : ∀ (m k : ℕ) (t : (Free.X A m) _⦋k⦌),
    ∃ c : Code P.G, c.rank ≤ m ∧ P.eval c = some ⟨k, (ιStage A m).app _ t⟩
  | 0, k, t => by
    obtain ⟨g, θ, rfl⟩ := P.generates k t
    refine ⟨.app k (Code.opCode θ) (.gen g), le_rfl, ?_⟩
    simp only [eval, Option.map_some, Code.opHom_opCode]
    congr 2
    exact (NatTrans.naturality_apply (ιStage A 0) θ.op (P.simplex g)).symm
  | m + 1, k, t => by
    rcases Free.stage_succ_cases A m _ t with ⟨t', rfl⟩ | ⟨⟨⟨n, i, hmap⟩, hnew⟩, y, rfl⟩
    · obtain ⟨c, hc, hv⟩ := exists_code_stage m k t'
      refine ⟨c, Nat.le_succ_of_le hc, ?_⟩
      rw [hv, ← NatTrans.comp_app_apply, Free.incl_ιStage]
    · change (Δ[n + 1] : SSet.{u}) _⦋k⦌ at y
      let hN : (Free.stage A m).New := ⟨⟨n, i, hmap⟩, hnew⟩
      choose c hc using fun j : Fin (n + 1) => exists_code_stage m n
        (yonedaEquiv (horn.ι i (i.succAbove j) (Fin.succAbove_ne i j) ≫ hmap))
      let fs : Code P.G := Code.ofList (List.ofFn c)
      have hfs : fs.rank ≤ m := Code.rank_ofList_le fun c' hc' => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc'
        exact (hc j).1
      have hfaces : IsHornWithFaces A n i (hmap ≫ ιStage A m) (P.evalList fs) := by
        rw [evalList_ofList]
        refine ⟨by simp, fun j => ?_⟩
        rw [List.getElem?_map, List.getElem?_ofFn]
        simp only [j.2, dite_true, Option.map_some, Fin.eta, (hc j).2]
        rfl
      have hcell : P.eval (.cell n i fs) =
          some ⟨n + 1, yonedaEquiv (Free.cellX A m hN ≫ ιStage A (m + 1))⟩ := by
        rw [eval, cellValue_eq i.2 (hmap ≫ ιStage A m) hfaces]
        exact congrArg (fun f => some (⟨n + 1, yonedaEquiv f⟩ : FreeSimplex A))
          (Free.fill_new A m hN)
      refine ⟨.app k (Code.opCode (stdSimplex.objEquiv y)) (.cell n i fs),
        Nat.succ_le_succ hfs, ?_⟩
      rw [eval, hcell]
      simp only [Option.map_some]
      rw [Code.opHom_opCode]
      congr 2
      change _ = (Free.cellX A m hN ≫ ιStage A (m + 1)).app _ y
      conv_rhs => rw [← yonedaEquiv.symm_apply_apply (Free.cellX A m hN ≫ ιStage A (m + 1))]
      rfl

/-- **The rank is the stage.** An `k`-simplex of `U F A` lies in stage `m` iff it is the value of
a code of rank `≤ m`. -/
theorem inStage_iff_exists_code (m k : ℕ) (s : (Free.obj A) _⦋k⦌) :
    InStage A m k s ↔ ∃ c : Code P.G, c.rank ≤ m ∧ P.eval c = some ⟨k, s⟩ := by
  constructor
  · rintro ⟨t, rfl⟩
    exact P.exists_code_stage m k t
  · rintro ⟨c, hc, hs⟩
    exact P.eval_inStage hc hs

/-- **Evaluation of codes is surjective** onto the simplices of `U F A`. -/
theorem eval_surjective (k : ℕ) (s : (Free.obj A) _⦋k⦌) :
    ∃ c : Code P.G, P.eval c = some ⟨k, s⟩ := by
  obtain ⟨m, t, rfl⟩ := Free.exists_stage_simplex A _ s
  obtain ⟨c, _, hc⟩ := P.exists_code_stage m k t
  exact ⟨c, hc⟩

variable {n : ℕ}

/-- The filler test on a code: `c` denotes an `n`-simplex of `U F A` with boundary `b`. -/
def IsFillerCode (b : UniformBoundary A n) (c : Code P.G) : Prop :=
  ∃ s : (Free.obj A) _⦋n⦌, P.eval c = some ⟨n, s⟩ ∧ ∂Δ[n].ι ≫ yonedaEquiv.symm s = b

/-- A filler code determines a strictly natural filler. -/
theorem IsFillerCode.exists_naturalFiller {b : UniformBoundary A n} {c : Code P.G}
    (hc : P.IsFillerCode b c) :
    ∃ ω : NatOp A (Δ[n] : SSet.{u}), IsNaturalFiller b ω ∧
      P.eval c = some ⟨n, yonedaEquiv (ω.op (free A) (unit A))⟩ := by
  obtain ⟨s, hs, hb⟩ := hc
  refine ⟨(NatOp.equiv A _).symm (yonedaEquiv.symm s), fun K x => ?_, ?_⟩
  · rw [NatOp.equiv_symm_op, ← Category.assoc, hb]
    rfl
  · rw [hs]
    congr 2
    exact (yonedaEquiv.apply_symm_apply s).symm.trans
      (congrArg yonedaEquiv ((NatOp.equiv A _).apply_symm_apply (yonedaEquiv.symm s)).symm)

/-- **Search theorem.** A uniform boundary has a strictly natural filler iff some code evaluates
to a filler. -/
theorem exists_naturalFiller_iff_exists_code (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔ ∃ c : Code P.G, P.IsFillerCode b c := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := (exists_naturalFiller_iff b).1 h
    obtain ⟨c, hc⟩ := P.eval_surjective n (yonedaEquiv σ)
    exact ⟨c, _, hc, by rw [Equiv.symm_apply_apply, hσ]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨ω, hω, _⟩ := hc.exists_naturalFiller
    exact ⟨ω, hω⟩

/-- **Stage-wise search theorem.** A filler exists at stage `m` iff some code of rank `≤ m`
evaluates to a filler. -/
theorem exists_stageFiller_iff_exists_code (b : UniformBoundary A n) (m : ℕ) :
    (∃ σ : (Δ[n] : SSet.{u}) ⟶ Free.X A m, IsStageFiller b m σ) ↔
      ∃ c : Code P.G, c.rank ≤ m ∧ P.IsFillerCode b c := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨c, hc, hv⟩ := P.exists_code_stage m n (yonedaEquiv σ)
    refine ⟨c, hc, _, hv, ?_⟩
    rw [← yonedaEquiv_comp, Equiv.symm_apply_apply]
    exact hσ
  · rintro ⟨c, hc, s, hs, hb⟩
    obtain ⟨t, rfl⟩ := P.eval_inStage hc hs
    refine ⟨yonedaEquiv.symm t, ?_⟩
    unfold IsStageFiller
    rw [← hb]
    congr 1
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Search over ℕ.** For an encodable set of generators, a uniform boundary has a strictly
natural filler iff the unbounded search over the natural numbers `N`, decoding `N` to a code and
testing it, succeeds. -/
theorem exists_naturalFiller_iff_exists_nat [Encodable P.G] (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔
      ∃ (N : ℕ) (c : Code P.G), Encodable.decode N = some c ∧ P.IsFillerCode b c := by
  rw [P.exists_naturalFiller_iff_exists_code]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Encodable.encode c, c, Encodable.encodek c, hc⟩
  · rintro ⟨_, c, _, hc⟩
    exact ⟨c, hc⟩

end Presentation

/-- For a degreewise encodable simplicial set, the generators of the presentation by all simplices
are encodable. -/
instance (A : SSet.{u}) [∀ k : ℕ, Encodable (A _⦋k⦌)] : Encodable (Presentation.all A).G :=
  inferInstanceAs (Encodable (Σ k : ℕ, A _⦋k⦌))

/-- **Search theorem for degreewise encodable input shapes.** -/
theorem exists_naturalFiller_iff_exists_nat (A : SSet.{u}) [∀ k : ℕ, Encodable (A _⦋k⦌)]
    {n : ℕ} (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔
      ∃ (N : ℕ) (c : Code (Presentation.all A).G),
        Encodable.decode N = some c ∧ (Presentation.all A).IsFillerCode b c :=
  (Presentation.all A).exists_naturalFiller_iff_exists_nat b

end NaturalCoherence
