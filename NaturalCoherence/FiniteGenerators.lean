module

public import NaturalCoherence.HornSearchNatural

@[expose] public section


/-! Computing the effective input from finite nondegenerate data.
A table stores restrictions of generators only in degrees at most the
dimension bound. Entries are a generator and a surjective operator.
No table of arbitrarily high-dimensional simplices is required. -/
open CategoryTheory Limits SSet Simplicial
namespace NaturalCoherence.HornSearch.FiniteGenerators

abbrev Sur (n k : ℕ) := { f : ⦋n⦌ ⟶ ⦋k⦌ // Function.Surjective f.toOrderHom }

def maps (n k : ℕ) : List (⦋n⦌ ⟶ ⦋k⦌) :=
  (allFuns (List.finRange (k+1)) (n+1)).filterMap fun f =>
    if h : Monotone f then some (SimplexCategory.mkHom ⟨f,h⟩) else none

lemma mem_maps {n k : ℕ} (f : ⦋n⦌ ⟶ ⦋k⦌) : f ∈ maps n k := by
  apply List.mem_filterMap.mpr
  exact ⟨f.toOrderHom, mem_allFuns _ _ _ (fun _ => List.mem_finRange _),
    by rw [dite_eq_left f.toOrderHom.monotone]; congr 1; ext i : 3; rfl⟩

def onto (n k : ℕ) : List (Sur n k) :=
  (maps n k).filterMap fun f =>
    if h : Function.Surjective f.toOrderHom then some ⟨f,h⟩ else none

lemma mem_onto {n k : ℕ} (f : Sur n k) : f ∈ onto n k :=
  List.mem_filterMap.mpr ⟨f.1,mem_maps _, by rw [dite_eq_left f.2]⟩

variable {N n k : ℕ}

abbrev Fac (N n k : ℕ) := Σ j : Fin (N+1), Sur n j.val × (⦋j.val⦌ ⟶ ⦋k⦌)

def factors (N n k : ℕ) : List (Fac N n k) :=
  (List.finRange (N+1)).flatMap fun j =>
    (onto n j.val).flatMap fun a => (maps j.val k).map fun b => ⟨j,a,b⟩

lemma exists_factor (f : ⦋n⦌ ⟶ ⦋k⦌) (hk : k ≤ N) :
    ∃ t ∈ factors N n k, decide (t.2.1.1 ≫ t.2.2 = f) = true := by
  let j : Fin (N+1) := ⟨(image f).len, Nat.lt_succ_of_le
    ((SimplexCategory.len_le_of_mono (image.ι f)).trans hk)⟩
  let a : Sur n j.val := ⟨factorThruImage f, SimplexCategory.epi_iff_surjective.mp inferInstance⟩
  refine ⟨⟨j,a,image.ι f⟩, ?_, decide_eq_true (image.fac f)⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨a,mem_onto _,List.mem_map.mpr ⟨image.ι f,mem_maps _,rfl⟩⟩⟩

def factorize (f : ⦋n⦌ ⟶ ⦋k⦌) (hk : k ≤ N) : Fac N n k :=
  ((factors N n k).find? fun t => decide (t.2.1.1 ≫ t.2.2 = f)).get (by
    rw [List.find?_isSome]; exact exists_factor f hk)

lemma factorize_spec (f : ⦋n⦌ ⟶ ⦋k⦌) (hk : k ≤ N) :
    (factorize f hk).2.1.1 ≫ (factorize f hk).2.2 = f :=
  of_decide_eq_true (p := (factorize f hk).2.1.1 ≫ (factorize f hk).2.2 = f)
    (List.find?_some (p := fun t : Fac N n k => decide (t.2.1.1 ≫ t.2.2 = f))
      (Option.some_get _).symm)

abbrev Code (num : Fin (N+1) → ℕ) (d : ℕ) :=
  Σ j : Fin (N+1), Fin (num j) × Sur d j.val

abbrev Table (num : Fin (N+1) → ℕ) :=
  ∀ (j : Fin (N+1)), Fin (num j) → ∀ (l : Fin (N+1)), (⦋l.val⦌ ⟶ ⦋j.val⦌) → Code num l.val

variable {num : Fin (N+1) → ℕ}

def act (t : Table num) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Code num n) : Code num m :=
  let a := factorize (θ ≫ x.2.2.1) (Nat.le_of_lt_succ x.1.isLt)
  let y := t x.1 x.2.1 a.1 a.2.2
  ⟨y.1, y.2.1, a.2.1.1 ≫ y.2.2.1, y.2.2.2.comp a.2.1.2⟩

def raw (t : Table num) : Raw where
  S := Code num
  deq _ := inferInstance
  act := act t
  enum d := (List.finRange (N+1)).flatMap fun j =>
    (List.finRange (num j)).flatMap fun g => (onto d j.val).map fun a => ⟨j,g,a⟩
  old _ _ := false

/-- The generator names enumerate exactly the nondegenerate simplices in each
degree up to N. The dimension hypothesis rules out any missing generators. -/
structure Names (A : SSet.{0}) (num : Fin (N+1) → ℕ) where
  name : ∀ j, Fin (num j) ≃ A.nonDegenerate j.val
  bound : ∀ k, A.nonDegenerate k → k ≤ N

namespace Names
variable {A : SSet.{0}} (g : Names A num)

def readCode {d : ℕ} (x : Code num d) : A _⦋d⦌ :=
  A.map x.2.2.1.op (g.name x.1 x.2.1).val

lemma bijective (d : ℕ) : Function.Bijective (g.readCode (d := d)) := by
  constructor
  · rintro ⟨i,a,f,hf⟩ ⟨j,b,k,hk⟩ h
    let : Epi f := SimplexCategory.epi_iff_surjective.mpr hf
    let : Epi k := SimplexCategory.epi_iff_surjective.mpr hk
    have e : i = j := Fin.ext (A.unique_nonDegenerate_dim _ f (g.name i a) rfl k (g.name j b) h)
    subst j
    have e' := (g.name i).injective
      (A.unique_nonDegenerate_simplex _ f (g.name i a) rfl k (g.name i b) h)
    have e'' := A.unique_nonDegenerate_map _ f (g.name i a) rfl k (g.name i b) h
    subst b; subst k; rfl
  · intro x
    obtain ⟨m,f,hf,y,e⟩ := A.exists_nonDegenerate x
    let j : Fin (N+1) := ⟨m, Nat.lt_succ_of_le (g.bound m y)⟩
    refine ⟨⟨j,(g.name j).symm y,f,SimplexCategory.epi_iff_surjective.mp hf⟩, ?_⟩
    change A.map f.op (g.name j ((g.name j).symm y)).val = x
    rw [Equiv.apply_symm_apply]; exact e.symm

/-- A finite set of equations checked on the supplied table, with no
conditions on the search itself or any higher-dimensional data. -/
def Correct (t : Table num) : Prop :=
  ∀ j a k f, g.readCode (t j a k f) = A.map f.op (g.name j a).val

variable {t : Table num}

lemma action (ht : g.Correct t) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Code num n) :
    g.readCode (act t θ x) = A.map θ.op (g.readCode x) := by
  let a := factorize (θ ≫ x.2.2.1) (Nat.le_of_lt_succ x.1.isLt)
  let y := t x.1 x.2.1 a.1 a.2.2
  change A.map (a.2.1.1 ≫ y.2.2.1).op (g.name y.1 y.2.1).val = _
  rw [op_comp, Functor.map_comp_apply]
  change A.map a.2.1.1.op (g.readCode (t _ _ _ _)) = _
  rw [ht, ← Functor.map_comp_apply, ← op_comp]
  have he : a.2.1.1 ≫ a.2.2 = θ ≫ x.2.2.1 := factorize_spec _ _
  rw [he, op_comp, Functor.map_comp_apply]
  rfl

lemma lawful (ht : g.Correct t) : (raw t).Lawful where
  act_id d x := by
    apply (g.bijective d).1
    change g.readCode (act t _ x) = _
    erw [g.action ht, op_id, Functor.map_id_apply]
  act_comp θ φ x := by
    apply (g.bijective _).1
    change g.readCode (act t (φ ≫ θ) x) = g.readCode (act t φ (act t θ x))
    erw [g.action ht, g.action ht, g.action ht, op_comp, Functor.map_comp_apply]
  enum_complete d x := List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨x.2.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2.2,mem_onto _,rfl⟩⟩⟩

noncomputable def inputIso (ht : g.Correct t) : input (g.lawful ht) ≅ A :=
  NatIso.ofComponents (fun n => (Equiv.ofBijective _ (g.bijective n.unop.len)).toIso) (by
    intro m n θ
    apply ConcreteCategory.hom_ext
    intro x
    exact g.action ht θ.unop x)

lemma exists_table : ∃ t : Table num, g.Correct t := by
  let e (d : ℕ) := Equiv.ofBijective _ (g.bijective d)
  exact ⟨fun j a k f => (e k.val).symm (A.map f.op (g.name j a).val),
    fun _ _ k _ => (e k.val).apply_symm_apply _⟩

noncomputable def freeIso (ht : g.Correct t) : (free (input (g.lawful ht))).X ≅ (free A).X :=
  (freeFunctor ⋙ ChosenKan.forget).mapIso (g.inputIso ht)

/-- The boundary words are over the supplied finite table. The boundary
and the natural operation itself are over the original simplicial set. -/
theorem search_iff (ht : g.Correct t) (b : UniformBoundary A (n+1))
    (w : Fin (n+2) → Word (raw t) n)
    (hw : Represents (g.lawful ht) w (b ≫ (g.freeIso ht).inv)) :
    (∃ ω, IsNaturalFiller b ω) ↔ ∃ m, (search w m).isSome := by
  rw [← exists_naturalFiller_iff_search _ _ _ hw, exists_naturalFiller_iff, exists_naturalFiller_iff]
  constructor
  · rintro ⟨σ,e⟩
    exact ⟨σ ≫ (g.freeIso ht).inv, by rw [← Category.assoc, e]⟩
  · rintro ⟨σ,e⟩
    exact ⟨σ ≫ (g.freeIso ht).hom, by rw [← Category.assoc, e, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]⟩

theorem terminates (ht : g.Correct t) (hA : WeaklyContractible A)
    (b : UniformBoundary A (n+1)) (w : Fin (n+2) → Word (raw t) n)
    (hw : Represents (g.lawful ht) w (b ≫ (g.freeIso ht).inv)) :
    ∃ m, (search w m).isSome :=
  (g.search_iff ht b w hw).1 (exists_naturalFiller_of_weaklyContractible hA b)

end Names

/-- Existence is classical for an abstract finite simplicial set. The
algorithm above takes the finite data as input and uses no such choice. -/
theorem finite_input (A : SSet.{0}) [A.Finite] :
    ∃ (N : ℕ) (num : Fin (N+1) → ℕ) (g : Names A num) (t : Table num), g.Correct t := by
  classical
  obtain ⟨d,hd⟩ := A.hasDimensionLT_of_finite
  let (m : ℕ) : Fintype (A.nonDegenerate m) := Fintype.ofFinite _
  let g : Names A (fun j : Fin (d+1) => Fintype.card (A.nonDegenerate j.val)) :=
    { name := fun j => (Fintype.equivFin _).symm
      bound := by
        intro k y
        by_contra! h
        obtain ⟨y,hy⟩ := y
        rw [A.nonDegenerate_eq_empty_of_hasDimensionLT d k h.le] at hy
        exact hy }
  exact ⟨d,_,g,g.exists_table⟩

end NaturalCoherence.HornSearch.FiniteGenerators

namespace NaturalCoherence.HornSearch
open Raw

theorem simplexLawful (k : ℕ) : (effSimplex k).Lawful := subSimplex_lawful _ _ _
theorem hornLawful (k : ℕ) (i : Fin (k+2)) : (effHorn k i).Lawful := by
  unfold effHorn
  apply subSimplex_lawful

noncomputable def effSimplexIso (k : ℕ) : input (simplexLawful k) ≅ Δ[k] :=
  NatIso.ofComponents (fun n =>
    (show (effSimplex k).S n.unop.len ≃ (Δ[k] : SSet.{0}).obj n from
      { toFun := fun s => simp' ⟨s.1,s.2.1⟩
        invFun := fun s => ⟨stdSimplex.asOrderHom s, (stdSimplex.asOrderHom s).monotone,rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun s => stdSimplex.ext _ _ (fun _ => rfl) }).toIso) (by
    intro m n θ
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

noncomputable def effHornIso (k : ℕ) (i : Fin (k+2)) :
    input (hornLawful k i) ≅ Λ[k+1,i] :=
  NatIso.ofComponents (fun n =>
    (show (effHorn k i).S n.unop.len ≃ (Λ[k+1,i] : SSet.{0}).obj n from
      { toFun := fun s => ⟨simp' ⟨s.1,s.2.1⟩,
          (inHorn_iff i ⟨s.1,s.2.1⟩).mp (of_decide_eq_true s.2.2)⟩
        invFun := fun s => ⟨stdSimplex.asOrderHom s.1, (stdSimplex.asOrderHom s.1).monotone,
          decide_eq_true ((inHorn_iff i (stdSimplex.asOrderHom s.1)).mpr s.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun s => Subtype.ext (stdSimplex.ext _ _ (fun _ => rfl)) }).toIso) (by
    intro m n θ
    apply ConcreteCategory.hom_ext
    intro x
    rfl)
end NaturalCoherence.HornSearch
