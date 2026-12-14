module

public import AutomaticCoherence
public import NaturalCoherence

@[expose] public section

namespace ACPrivate
open HigherLambdaModel.Lambda.ExtensionalKan
variable (K : KanComplex)

def constant (x : K.Obj) : (n : ℕ) → K.Simplex n
  | 0 => x
  | n+1 => K.degen n 0 (constant x n)

lemma face (x : K.Obj) (n i : ℕ) (hi : i ≤ n+1) :
    K.face n i (constant K x (n+1)) = constant K x n := by
  induction n generalizing i with
  | zero =>
    interval_cases i
    · exact K.face_degen0_eq x
    · exact K.face_degen0_succ x
  | succ n ih =>
    rw [constant]
    match i with
    | 0 => exact K.face_degen_eq n _ (Nat.zero_le _)
    | 1 => exact K.face_degen_succ n _ (Nat.zero_le _)
    | j+2 =>
      rw [K.face_degen_gt n _ (by omega) hi, ih _ (by omega)]
      rfl

lemma inj (n : ℕ) : Function.Injective (fun x => constant K x n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro a b e
    have h := congrArg (K.face n 0) e
    simp only [face K _ n 0 (Nat.zero_le _)] at h
    exact ih h

def Entire {n m : ℕ} (L : Horn K.toSimplicialSet n m) (x : K.Obj) :=
  ∀ i, i ≤ n+1 → ∀ h : i ≠ m, L.facet i h = constant K x n

lemma unique {n m : ℕ} (L : Horn K.toSimplicialSet n m) {x y : K.Obj}
    (a : Entire K L x) (b : Entire K L y) : x = y := by
  apply inj K n
  by_cases h : 0 = m
  · exact (a 1 (by omega) (by omega)).symm.trans (b 1 (by omega) (by omega))
  · exact (a 0 (by omega) h).symm.trans (b 0 (by omega) h)

open Classical in
noncomputable def normalized : KanComplex where
  toSimplicialSet := K.toSimplicialSet
  fill {n m} L := if h : ∃ x, Entire K L x then constant K h.choose (n+1) else K.fill L
  fill_spec {n m} L i hi hmi := by
    split
    · next h => exact (face K _ n i hi).trans (h.choose_spec i hi hmi).symm
    · exact K.fill_spec L hi hmi

theorem normalize_all {n m : ℕ} (L : Horn K.toSimplicialSet n m)
    (x : K.Obj) (h : Entire K L x) :
    (normalized K).fill L = constant K x (n+1) := by
  classical
  change (if a : ∃ y, Entire K L y then constant K a.choose (n+1) else K.fill L) = _
  rw [dite_eq_left (show ∃ y, Entire K L y from ⟨x,h⟩)]
  congr 1
  exact unique K L (Exists.choose_spec (show ∃ y, Entire K L y from ⟨x,h⟩)) h

#print axioms normalize_all

open scoped Topology Topology.Homotopy
theorem subtract {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q)
    (g : π_ 2 _ (K.toSimplicialSet.realizedVertex a)) :
    K.trackDiffPi2 y (g • x) = K.trackDiffPi2 y x * g⁻¹ := by
  apply (K.existsUnique_trackPi2Smul (g • x) y).unique (K.trackDiffPi2_smul y _)
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, K.trackDiffPi2_smul]

#print axioms subtract

open NaturalCoherence NaturalCoherence.Lambda NaturalCoherence.LambdaKan
noncomputable section
def changeFill : NewFillers K := ⟨(normalized K).fill, (normalized K).fill_spec⟩

variable (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d) (d : TM)
variable {u v : (KA2c (A d) (c d)).Obj} (p : (KA2c (A d) (c d)).PathSpace u v)
abbrev Cell := (changeFill (TKan A c)).model.Path2 ((changeFill (TKan A c)).path ((ι (fun i => KA2c (A i) (c i)) d).path p)) ((changeFill (TKan A c)).path ((ι (fun i => KA2c (A i) (c i)) d).path p))
def coord (w : Cell A c d p) := label A c d p ((changeFill (TKan A c)).path2Back w)

theorem coord_iff (w z : Cell A c d p) :
    Nonempty ((changeFill (TKan A c)).model.Path3 w z) ↔ coord A c d p w = coord A c d p z := by
  unfold coord
  rw [← label_iff]
  exact ⟨fun ⟨h⟩ => ⟨(changeFill (TKan A c)).path3Back h⟩,fun ⟨h⟩ => ⟨(changeFill (TKan A c)).path3 h⟩⟩

def allClasses :
    Quot (fun w z : Cell A c d p => Nonempty ((changeFill (TKan A c)).model.Path3 w z)) ≃ A d where
  toFun := Quot.lift (coord A c d p) (fun w z => (coord_iff A c d p w z).1)
  invFun a := Quot.mk _ ((changeFill (TKan A c)).path2 ((ι (fun i => KA2c (A i) (c i)) d).path2 (KA2c.mkPath2 p p a)))
  left_inv w := by
    induction w using Quot.inductionOn with | _ w =>
    apply Quot.sound
    apply (coord_iff A c d p _ _).2
    change label A c d p ((ι (fun i => KA2c (A i) (c i)) d).path2
      (KA2c.mkPath2 p p (coord A c d p w))) = coord A c d p w
    rw [label_inclusion, KA2c.val_mkPath2]
  right_inv a := by
    change label A c d p ((ι (fun i => KA2c (A i) (c i)) d).path2 (KA2c.mkPath2 p p a)) = a
    rw [label_inclusion, KA2c.val_mkPath2]

theorem zero_coord : coord A c d p ((changeFill (TKan A c)).model.reflPath2 ((changeFill (TKan A c)).path ((ι (fun i => KA2c (A i) (c i)) d).path p))) = 0 :=
  label_zero A c d p

theorem add_coord (w z : Cell A c d p) :
    coord A c d p ((changeFill (TKan A c)).model.transPath2 w z) = coord A c d p w + coord A c d p z := by
  have e := (changeFill (TKan A c)).verticalCompComparison ((changeFill (TKan A c)).path2Back w) ((changeFill (TKan A c)).path2Back z)
  exact ((coord_iff A c d p _ _).mp ⟨e⟩).symm.trans (label_add A c d p _ _)

#print axioms allClasses
#print axioms zero_coord
#print axioms add_coord
end
end ACPrivate

namespace ACPrivate
open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open NaturalCoherence.Lambda

/-- Other members of a sound class can have entirely different semantics. -/
theorem sound_class {I : Type*} (agrees : I → Term → Term → Prop)
    (sound : ∀ i M N, BetaEtaConv M N → agrees i M N)
    (contains : ∃ i, ∀ M N, agrees i M N ↔ ∀ ρ, termModel.den M ρ = termModel.den N ρ)
    (M N : Term) : (∀ i, agrees i M N) ↔ BetaEtaConv M N := by
  obtain ⟨j,hj⟩ := contains
  exact ⟨fun h => (termModel_complete M N).mp ((hj M N).mp (h j) generic),
    fun h i => sound i M N h⟩
#print axioms sound_class
end ACPrivate

namespace ACPrivate
open HigherLambdaModel.Lambda.ExtensionalKan CategoryTheory Pi2Torsor
variable (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}

theorem inhabited_iff :
    Nonempty (VerticalClasses.Hom K p q) ↔ Nonempty ((K.realizedEdge p).Homotopy (K.realizedEdge q)) := by
  constructor
  · rintro ⟨x⟩
    induction x using Quotient.inductionOn with
    | _ h => exact ⟨K.realizedPath2 h⟩
  · rintro ⟨h⟩
    obtain ⟨η,_⟩ := K.realizedPath2_class_full h
    exact ⟨VerticalClasses.ofPath2 K η⟩

theorem orientation (y x : VerticalClasses.Hom K p q) :
    whiskerEnd (K.realizedEdge p)
        (pi2MulEquiv _ (K.trackDiffPi2 y x)).asHom =
      K.trackGeomEquiv y ≫ Groupoid.inv (K.trackGeomEquiv x) := by
  rw [KanComplex.trackDiffPi2, MulEquiv.apply_symm_apply]
  have h := diff_act (K.trackGeomEquiv y) (K.trackGeomEquiv x)
  rw [act_eq_whisker_left] at h
  apply (cancel_mono (K.trackGeomEquiv x)).mp
  rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  exact h

#print axioms inhabited_iff
#print axioms orientation
end ACPrivate
