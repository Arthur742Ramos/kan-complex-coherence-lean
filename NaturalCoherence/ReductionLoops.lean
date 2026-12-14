module

public import NaturalCoherence.LambdaKanBridge
public import NaturalCoherence.BasedSphereExamples
public import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

@[expose] public section


open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.ReductionLoops
noncomputable section

variable (K : NKan) (x : K.Obj)

/-- Includes the terminating reflexivity in the archived list recursion. -/
def iter : ℕ → K.PathSpace x x
  | 0 => K.reflPath x
  | n+1 => K.compPath (K.reflPath x) (iter n)

def null : ∀ n, K.Path2 (iter K x n) (K.reflPath x)
  | 0 => K.reflPath2 _
  | n+1 => K.transPath2 (K.leftUnitorPath2 (iter K x n)) (null n)

def compare (m n : ℕ) : K.Path2 (iter K x m) (iter K x n) :=
  K.transPath2 (null K x m) (K.symmPath2 (null K x n))

theorem strict {L : NKan} (F : NKan.Hom K L) (n : ℕ) :
    F.path (iter K x n) = iter L (F.obj x) n := by
  apply NKan.pathSpace_ext
  symm
  induction n with
  | zero => exact F.reflPath_map x _ rfl
  | succ n h => exact F.compPath_map _ _ _ _ (F.reflPath_map x _ rfl) h

lemma archived (M : ExtensionalKanComplex) (n : ℕ) :
    iter M.toKanComplex (LambdaKan.pt M) n = LambdaKan.E M n := by
  induction n with
  | zero => rfl
  | succ n h => rw [iter, LambdaKan.E_succ, h]

open VerticalClasses in
lemma inverse_nonzero {a b : K.Obj} {p q : K.PathSpace a b}
    (e : p = q) (α β : K.Path2 p q) (γ : K.Path2 q p)
    (hβ : β.simplex = (K.reflPath2 q).simplex)
    (hγ : γ.simplex = (K.reflPath2 q).simplex)
    (h : IsEmpty (K.Path3 α β)) : IsEmpty (K.Path3 (K.symmPath2 α) γ) := by
  subst p
  have b' : β = K.reflPath2 q := NKan.path2_ext hβ
  have g' : γ = K.reflPath2 q := NKan.path2_ext hγ
  subst β; subst γ
  constructor
  intro t
  have ht : inverse K (ofPath2 K α) = identity K q := (equal_iff_path3 K _ _).2 ⟨t⟩
  have e' := comp_inverse K (ofPath2 K α)
  rw [ht, comp_identity] at e'
  exact h.false ((equal_iff_path3 K _ _).1 e').some

open BasedSphereExamples

theorem specialize (n : ℕ) : iter NK aK n = eK := by
  induction n with
  | zero => rfl
  | succ n h => exact (congrArg (NK.compPath eK) h).trans compPath_eK

def erasing : NK.Path2 (iter NK aK 1) (iter NK aK 2) :=
  NK.symmPath2 (NK.leftUnitorPath2 (iter NK aK 1))

/-- Even after both endpoints specialize to the same edge, the comparison
cannot be joined to any degenerate comparison by a 3-cell. -/
theorem erasing_nonzero (β : NK.Path2 (iter NK aK 1) (iter NK aK 2))
    (hβ : β.simplex = (NK.reflPath2 eK).simplex) : IsEmpty (NK.Path3 erasing β) := by
  have aux (q : NK.PathSpace aK aK) (hq : q = eK)
      (γ : NK.Path2 q (NK.compPath eK q)) (hγ : γ.simplex = (NK.reflPath2 eK).simplex) :
      IsEmpty (NK.Path3 (NK.symmPath2 (NK.leftUnitorPath2 q)) γ) := by
    subst q
    exact inverse_nonzero NK compPath_eK lamK idCellK γ rfl hγ not_path3K.1
  exact aux _ (specialize 1) β hβ

theorem erasing_distinct :
    ∃ β : NK.Path2 (iter NK aK 1) (iter NK aK 2),
      β.simplex = (NK.reflPath2 eK).simplex ∧ IsEmpty (NK.Path3 erasing β) := by
  have aux (p q : NK.PathSpace aK aK) (hp : p = eK) (hq : q = eK) :
      ∃ β : NK.Path2 p q, β.simplex = (NK.reflPath2 eK).simplex := by
    subst p; subst q
    exact ⟨NK.reflPath2 _,rfl⟩
  obtain ⟨β,hβ⟩ := aux _ _ (specialize 1) (specialize 2)
  exact ⟨β,hβ,erasing_nonzero β hβ⟩

open LambdaKan LambdaKan.KA2c

theorem unitor_labels {A : Type} [AddCommGroup A] (c : A)
    {u v : (KA2c A c).Obj} (p : (KA2c A c).PathSpace u v) :
    val ((KA2c A c).leftUnitorPath2 p).simplex = -c ∧
    val ((KA2c A c).rightUnitorPath2 p).simplex = -c := by
  constructor
  · change val ((KA2c A c).face 2 1 ((KA2c A c).fill ((KA2c A c).leftUnitorHorn p))) = _
    rw [val_fill_face1]
    simp only [KanComplex.leftUnitorHorn, Nat.reduceEqDiff, ↓reduceDIte, val_reflPath2,
      val_sourceDegenerateTriangle, val_compTriangle, zero_add, zero_sub]
  · change val ((KA2c A c).face 2 1 ((KA2c A c).fill ((KA2c A c).rightUnitorHorn p))) = _
    rw [val_fill_face1]
    simp only [KanComplex.rightUnitorHorn, Nat.reduceEqDiff, ↓reduceDIte, val_reflPath2,
      val_compTriangle, zero_add, zero_sub]

open HigherLambdaModel.Lambda.HigherTerms Term

/-- The erasing redex with free variables y and w. The body of λx.y
is index 1 under the binder. -/
def eraseSource := app (lam (var 1)) (app I (var 1))
def eraseMiddle := app (lam (var 1)) (var 1)
def short : ReductionSeq eraseSource (var 0) :=
  .step (.beta (.beta (var 1) (app I (var 1)))) (.refl _)
def long : ReductionSeq eraseSource (var 0) :=
  .step (.beta (.appR (.beta (var 0) (var 1))))
    (.step (.beta (.beta (var 1) (var 1))) (.refl _))

theorem erased_lengths : short.length = 1 ∧ long.length = 2 := ⟨rfl,rfl⟩

/-- The two positions in I (I T) reduce to the same middle term.
No inequality of proof-irrelevant step witnesses is asserted. -/
def outer (t : Term) : ReductionSeq (app I (app I t)) (app I t) :=
  .single (.beta (.beta (var 0) (app I t)))
def inner (t : Term) : ReductionSeq (app I (app I t)) (app I t) :=
  .single (.beta (.appR (.beta (var 0) t)))
def finish (t : Term) : ReductionSeq (app I t) t :=
  .single (.beta (.beta (var 0) t))

theorem nested_zero {A : Type} [AddCommGroup A] (c : A) (t : Term)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    val ((homotopy2_in_Theory2 (KA2E A c)
      (Homotopy2.ofDiamond (outer t) (inner t) (finish t) (finish t))) ρ).simplex = 0 := by
  rw [val_diamond]
  exact sub_self _

end
end NaturalCoherence.ReductionLoops
