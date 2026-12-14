module

public import NaturalCoherence.WeakContractible

@[expose] public section


/-! Three simultaneous independent filler choices. The first-appearance
construction follows ChosenKan, Free and Universal with a tag on each
generating horn. Tags are retained when extending a map and in the
uniqueness induction. This implements the three-choice case of §6. -/

open CategoryTheory Limits Simplicial SSet MonoidalClosed CartesianMonoidalCategory HomotopicalAlgebra
open modelCategoryQuillen
universe u
namespace NaturalCoherence.Triple

/-- An ordinary horn `Λ[n + 1, i] ⟶ X` in a simplicial set, packaged with its dimension
data. -/
structure HornIn (X : SSet.{u}) : Type u where
  tag : Fin 3
  n : ℕ
  i : Fin (n + 2)
  map : (Λ[n + 1, i] : SSet.{u}) ⟶ X

/-- A chosen Kan complex: a simplicial set with three chosen fillers for every ordinary horn
of dimension `≥ 1`. -/
structure ChosenKan : Type (u + 1) where
  /-- The underlying simplicial set. -/
  X : SSet.{u}
  /-- The chosen filler of a horn. -/
  fill : Fin 3 → ∀ {n : ℕ} {i : Fin (n + 2)}, ((Λ[n + 1, i] : SSet.{u}) ⟶ X) → (Δ[n + 1] ⟶ X)
  /-- The chosen filler extends the horn. -/
  fill_spec : ∀ (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
    Λ[n + 1, i].ι ≫ fill tag h = h

namespace ChosenKan

attribute [reassoc (attr := simp)] fill_spec

/-- A strict map of chosen Kan complexes: a simplicial map preserving the chosen fillers. -/
structure Hom (K L : ChosenKan.{u}) : Type u where
  /-- The underlying simplicial map. -/
  hom : K.X ⟶ L.X
  /-- Preservation of the chosen fillers. -/
  strict : ∀ (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ K.X),
    K.fill tag h ≫ hom = L.fill tag (h ≫ hom)

@[ext]
lemma Hom.ext' {K L : ChosenKan.{u}} {f g : Hom K L} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category ChosenKan.{u} where
  Hom := Hom
  id K := ⟨𝟙 _, fun tag {_ _} h => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun tag {_ _} h => by
    rw [← Category.assoc, f.strict, g.strict, Category.assoc]⟩

@[simp] lemma id_hom (K : ChosenKan.{u}) : Hom.hom (𝟙 K) = 𝟙 K.X := rfl

@[simp] lemma comp_hom {K L M : ChosenKan.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

@[ext]
lemma hom_ext {K L : ChosenKan.{u}} {f g : K ⟶ L} (h : f.hom = g.hom) : f = g :=
  Hom.ext' h

/-- The forgetful functor `U` from chosen Kan complexes and strict maps to simplicial sets. -/
@[simps]
def forget : ChosenKan.{u} ⥤ SSet.{u} where
  obj K := K.X
  map f := f.hom

/-- The underlying simplicial set of a chosen Kan complex is a Kan complex (in Mathlib's sense:
fibrant for the Kan–Quillen fibrations). -/
instance kanComplex (K : ChosenKan.{u}) : KanComplex K.X := by
  rw [KanComplex.iff]
  intro n i f hf
  exact ⟨K.fill 0 hf.desc, fun j hj => by
    rw [← horn.ι_ι i j hj, Category.assoc, K.fill_spec, hf.ι_desc]⟩


end ChosenKan

namespace Free

/-- A stage of the construction: the current simplicial set together with the previous one. -/
structure Stage : Type (u + 1) where
  prev : SSet.{u}
  cur : SSet.{u}
  inc : prev ⟶ cur

namespace Stage

variable (S : Stage.{u})

/-- Horns of the current stage that do not factor through the previous stage. -/
abbrev New : Type u :=
  { h : HornIn S.cur // ¬ ∃ g : (Λ[h.n + 1, h.i] : SSet.{u}) ⟶ S.prev, g ≫ S.inc = h.map }

/-- The coproduct of the new horns. -/
noncomputable abbrev hornSum : SSet.{u} := ∐ fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})

/-- The coproduct of the corresponding standard simplices. -/
noncomputable abbrev simplexSum : SSet.{u} := ∐ fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})

/-- The coproduct of the horn inclusions. -/
noncomputable def attach : S.hornSum ⟶ S.simplexSum :=
  Limits.Sigma.map fun h => Λ[h.1.n + 1, h.1.i].ι

/-- The new horns, glued into the current stage. -/
noncomputable def glue : S.hornSum ⟶ S.cur :=
  Sigma.desc fun h => h.1.map

/-- The next simplicial set: attach one simplex along every new horn. -/
noncomputable abbrev next : SSet.{u} := pushout S.glue S.attach

/-- The inclusion of the current stage into the next one. -/
noncomputable def toNext : S.cur ⟶ S.next := pushout.inl _ _

/-- The simplex attached along a new horn. -/
noncomputable def cell (h : S.New) : Δ[h.1.n + 1] ⟶ S.next :=
  Sigma.ι (fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})) h ≫ pushout.inr _ _

@[reassoc]
lemma ι_glue (h : S.New) :
    Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.glue = h.1.map :=
  Sigma.ι_comp_desc _ _

@[reassoc]
lemma ι_attach (h : S.New) :
    Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.attach =
      Λ[h.1.n + 1, h.1.i].ι ≫ Sigma.ι (fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})) h :=
  Limits.Sigma.ι_map _ _

@[reassoc]
lemma horn_cell (h : S.New) : Λ[h.1.n + 1, h.1.i].ι ≫ S.cell h = h.1.map ≫ S.toNext := by
  calc Λ[h.1.n + 1, h.1.i].ι ≫ S.cell h
      = (Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.attach) ≫
          pushout.inr S.glue S.attach := by
        rw [ι_attach]; simp only [cell, Category.assoc]
    _ = Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.glue ≫
          pushout.inl S.glue S.attach := by
        rw [Category.assoc, ← pushout.condition]
    _ = h.1.map ≫ S.toNext := by
        rw [← Category.assoc, ι_glue]; rfl

/-- The next stage. -/
noncomputable def step : Stage.{u} := ⟨S.cur, S.next, S.toNext⟩

instance mono_attach : Mono S.attach := by
  unfold attach; infer_instance

instance mono_toNext : Mono S.toNext := by
  have := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{u})
    (IsPushout.of_hasPushout S.glue S.attach) (S.mono_attach)
  exact this

/-- Maps out of the next stage: a map out of the current stage together with an extension of
each new horn. -/
noncomputable def descNext {Y : SSet.{u}} (x : S.cur ⟶ Y)
    (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc : ∀ h : S.New, Λ[h.1.n + 1, h.1.i].ι ≫ c h = h.1.map ≫ x) : S.next ⟶ Y :=
  pushout.desc x (Sigma.desc c) (by
    apply Sigma.hom_ext
    intro h
    rw [ι_glue_assoc, ι_attach_assoc, Sigma.ι_comp_desc]
    exact (hc h).symm)

@[reassoc (attr := simp)]
lemma toNext_descNext {Y : SSet.{u}} (x : S.cur ⟶ Y) (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc) : S.toNext ≫ S.descNext x c hc = x :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma cell_descNext {Y : SSet.{u}} (x : S.cur ⟶ Y) (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc) (h : S.New) : S.cell h ≫ S.descNext x c hc = c h := by
  rw [cell, Category.assoc, descNext, pushout.inr_desc]
  exact Sigma.ι_comp_desc _ _

lemma next_hom_ext {Y : SSet.{u}} {f g : S.next ⟶ Y} (h₁ : S.toNext ≫ f = S.toNext ≫ g)
    (h₂ : ∀ h : S.New, S.cell h ≫ f = S.cell h ≫ g) : f = g := by
  apply pushout.hom_ext h₁
  apply Sigma.hom_ext
  intro h
  have := h₂ h
  simp only [cell, Category.assoc] at this
  exact this

end Stage

variable (A : SSet.{u})

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The unique map out of the empty simplicial set. -/
def emptyTo (Y : SSet.{u}) : emptySSet ⟶ Y where
  app _ := ↾fun (x : PEmpty) => x.elim
  naturality _ _ _ := by ext (x : PEmpty); exact x.elim

/-- No horn of dimension `≥ 1` maps to the empty simplicial set. -/
lemma not_horn_to_empty {n : ℕ} {i : Fin (n + 2)}
    (g : (Λ[n + 1, i] : SSet.{u}) ⟶ emptySSet) : False :=
  (g.app _ (horn.face i (i.succAbove 0) (Fin.succAbove_ne i 0))).elim

/-- The stages of the free construction on `A`. -/
noncomputable def stage : ℕ → Stage.{u}
  | 0 => ⟨emptySSet, A, emptyTo A⟩
  | m + 1 => (stage m).step

/-- The `m`-th stage simplicial set. -/
noncomputable abbrev X (m : ℕ) : SSet.{u} := (stage A m).cur

lemma stage_succ_prev (m : ℕ) : (stage A (m + 1)).prev = X A m := rfl

/-- The inclusion of stage `m` into stage `m + 1`. -/
noncomputable def incl (m : ℕ) : X A m ⟶ X A (m + 1) := (stage A m).toNext

lemma stage_succ_inc (m : ℕ) : (stage A (m + 1)).inc = incl A m := rfl

instance mono_incl (m : ℕ) : Mono (incl A m) := (stage A m).mono_toNext

/-- The simplex attached at stage `m + 1` along a new horn of stage `m`. -/
noncomputable def cellX (m : ℕ) (hN : (stage A m).New) : Δ[hN.1.n + 1] ⟶ X A (m + 1) :=
  (stage A m).cell hN

@[reassoc]
lemma horn_cellX (m : ℕ) (hN : (stage A m).New) :
    Λ[hN.1.n + 1, hN.1.i].ι ≫ cellX A m hN = hN.1.map ≫ incl A m :=
  (stage A m).horn_cell hN

/-- Maps out of stage `m + 1`. -/
noncomputable def descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y)
    (hc : ∀ h : (stage A m).New, Λ[h.1.n + 1, h.1.i].ι ≫ c h = h.1.map ≫ x) :
    X A (m + 1) ⟶ Y :=
  (stage A m).descNext x c hc

@[reassoc (attr := simp)]
lemma incl_descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y) (hc) :
    incl A m ≫ descX A m x c hc = x :=
  (stage A m).toNext_descNext x c hc

@[reassoc (attr := simp)]
lemma cellX_descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y) (hc) (h : (stage A m).New) :
    cellX A m h ≫ descX A m x c hc = c h :=
  (stage A m).cell_descNext x c hc h

lemma X_succ_hom_ext {Y : SSet.{u}} (m : ℕ) {f g : X A (m + 1) ⟶ Y}
    (h₁ : incl A m ≫ f = incl A m ≫ g)
    (h₂ : ∀ h : (stage A m).New, cellX A m h ≫ f = cellX A m h ≫ g) : f = g :=
  (stage A m).next_hom_ext h₁ h₂

/-- The sequential diagram of stages. -/
noncomputable abbrev diagram : ℕ ⥤ SSet.{u} := Functor.ofSequence (incl A)

lemma diagram_map_mono {i j : ℕ} (f : i ⟶ j) : Mono ((diagram A).map f) := by
  have hij : i ≤ j := leOfHom f
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero =>
    have : f = 𝟙 _ := Subsingleton.elim _ _
    subst this; rw [CategoryTheory.Functor.map_id]; infer_instance
  | succ k ih =>
    have : f = homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_add_right (i + k) 1) :=
      Subsingleton.elim _ _
    rw [this, Functor.map_comp]
    have h1 := ih (homOfLE (Nat.le_add_right i k)) (Nat.le_add_right i k)
    have h2 : (diagram A).map (homOfLE (Nat.le_add_right (i + k) 1)) = incl A (i + k) :=
      Functor.ofSequence_map_homOfLE_succ _ _
    rw [h2]
    exact @mono_comp _ _ _ _ _ _ h1 _ (mono_incl A (i + k))

/-- The free chosen Kan complex, as a simplicial set: the colimit of the stages. -/
noncomputable def obj : SSet.{u} := colimit (diagram A)

/-- The colimit injection of stage `m`. -/
noncomputable def ιStage (m : ℕ) : X A m ⟶ obj A := colimit.ι (diagram A) m

@[reassoc (attr := simp)]
lemma incl_ιStage (m : ℕ) : incl A m ≫ ιStage A (m + 1) = ιStage A m := by
  have := colimit.w (diagram A) (homOfLE (Nat.le_add_right m 1))
  rw [Functor.ofSequence_map_homOfLE_succ] at this
  exact this

lemma map_ιStage {i j : ℕ} (f : i ⟶ j) : (diagram A).map f ≫ ιStage A j = ιStage A i :=
  colimit.w (diagram A) f

attribute [local instance] Cardinal.fact_isRegular_aleph0

instance : IsCardinalFiltered ℕ Cardinal.aleph0 :=
  (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance

/-- Every map from a finite simplicial set to `F A` factors through a finite stage. -/
lemma exists_factor {Y : SSet.{u}} [Y.Finite] (f : Y ⟶ obj A) :
    ∃ (m : ℕ) (g : Y ⟶ X A m), g ≫ ιStage A m = f :=
  IsCardinalPresentable.exists_hom_of_isColimit (κ := Cardinal.aleph0)
    (colimit.isColimit (diagram A)) f

/-- The colimit injections are monomorphisms. -/
instance mono_ιStage (m : ℕ) : Mono (ιStage A m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro a b hab
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  let a' : Δ[k] ⟶ X A m := SSet.yonedaEquiv.symm a
  let b' : Δ[k] ⟶ X A m := SSet.yonedaEquiv.symm b
  have h : a' ≫ ιStage A m = b' ≫ ιStage A m := by
    apply SSet.yonedaEquiv.injective
    simp only [a', b', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hab
  obtain ⟨j, v, hv⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (κ := Cardinal.aleph0)
    (colimit.isColimit (diagram A)) a' b' h
  have hm := diagram_map_mono A v
  have : a' = b' := hm.right_cancellation _ _ hv
  simpa [a', b'] using congrArg SSet.yonedaEquiv this

/-- The horn data of a horn of `F A` at its least stage. -/
structure Least {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) where
  m : ℕ
  g : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m
  fac : g ≫ ιStage A m = h
  least : ∀ m' < m, ¬ ∃ g' : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m', g' ≫ ιStage A m' = h

lemma exists_stage {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    ∃ m, ∃ g : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m, g ≫ ιStage A m = h :=
  exists_factor A h

/-- The least stage through which a horn factors. -/
noncomputable def least {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Least A h := by
  classical
  let m := Nat.find (exists_stage A h)
  exact
    { m := m
      g := (Nat.find_spec (exists_stage A h)).choose
      fac := (Nat.find_spec (exists_stage A h)).choose_spec
      least := fun m' hm' => Nat.find_min (exists_stage A h) hm' }

/-- The factorization at the least stage is a new horn of that stage. -/
lemma least_isNew {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A)
    (L : Least A h) :
    ¬ ∃ g' : (Λ[n + 1, i] : SSet.{u}) ⟶ (stage A L.m).prev, g' ≫ (stage A L.m).inc = L.g := by
  rintro ⟨g', hg'⟩
  obtain ⟨m, g, fac, least⟩ := L
  cases m with
  | zero =>
    -- the previous stage of stage 0 is empty; a horn of dimension `≥ 1` is nonempty.
    exact not_horn_to_empty g'
  | succ m =>
    apply least m (Nat.lt_succ_self m)
    obtain ⟨g'', hg''⟩ : ∃ g'' : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m, g'' ≫ incl A m = g :=
      ⟨g', hg'⟩
    refine ⟨g'', ?_⟩
    rw [← fac, ← hg'', Category.assoc, incl_ιStage]

/-- A horn of `F A`, read as a new horn of its least stage. -/
noncomputable abbrev leastNew (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    (stage A (least A h).m).New :=
  ⟨⟨tag, n, i, (least A h).g⟩, least_isNew A h (least A h)⟩

/-- The chosen filler of a horn of `F A`: the simplex attached for it at its least stage. -/
noncomputable def fill (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Δ[n + 1] ⟶ obj A :=
  cellX A (least A h).m (leastNew A tag h) ≫ ιStage A ((least A h).m + 1)

lemma fill_spec (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Λ[n + 1, i].ι ≫ fill A tag h = h := by
  have h₁ : Λ[n + 1, i].ι ≫ cellX A (least A h).m (leastNew A tag h) =
      (least A h).g ≫ incl A (least A h).m :=
    horn_cellX A (least A h).m (leastNew A tag h)
  calc Λ[n + 1, i].ι ≫ fill A tag h
      = (Λ[n + 1, i].ι ≫ cellX A (least A h).m (leastNew A tag h)) ≫
          ιStage A ((least A h).m + 1) := (Category.assoc _ _ _).symm
    _ = ((least A h).g ≫ incl A (least A h).m) ≫ ιStage A ((least A h).m + 1) :=
        congrArg (· ≫ ιStage A ((least A h).m + 1)) h₁
    _ = h := by rw [Category.assoc, incl_ιStage, (least A h).fac]

end Free

/-- The free chosen Kan complex `F A` on a simplicial set `A`. -/
noncomputable abbrev free (A : SSet.{u}) : ChosenKan.{u} where
  X := Free.obj A
  fill := Free.fill A
  fill_spec := Free.fill_spec A

/-- The unit `ι_A : A ⟶ U (F A)`. -/
noncomputable abbrev unit (A : SSet.{u}) : A ⟶ (free A).X := Free.ιStage A 0

instance mono_unit (A : SSet.{u}) : Mono (unit A) := Free.mono_ιStage A 0


namespace Free

variable (A : SSet.{u})

/-- Maps out of `F A` from compatible stage maps. -/
noncomputable def descStages {Y : SSet.{u}} (f : ∀ m, X A m ⟶ Y)
    (hf : ∀ m, incl A m ≫ f (m + 1) = f m) : obj A ⟶ Y :=
  colimit.desc (diagram A)
    ⟨Y, NatTrans.ofSequence (G := (Functor.const ℕ).obj Y) f (fun m => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (hf m).trans (Category.comp_id _).symm)⟩

@[reassoc (attr := simp)]
lemma ιStage_descStages {Y : SSet.{u}} (f : ∀ m, X A m ⟶ Y)
    (hf : ∀ m, incl A m ≫ f (m + 1) = f m) (m : ℕ) :
    ιStage A m ≫ descStages A f hf = f m :=
  colimit.ι_desc _ _

lemma obj_hom_ext {Y : SSet.{u}} {f g : obj A ⟶ Y} (h : ∀ m, ιStage A m ≫ f = ιStage A m ≫ g) :
    f = g :=
  colimit.hom_ext h

lemma map_ιStage' {i j : ℕ} (hij : i ≤ j) :
    (diagram A).map (homOfLE hij) ≫ ιStage A j = ιStage A i :=
  map_ιStage A (homOfLE hij)

/-- Any two least-stage factorizations agree. -/
instance {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Subsingleton (Least A h) := ⟨fun L L' => by
  obtain ⟨m, g, fac, least⟩ := L
  obtain ⟨m', g', fac', least'⟩ := L'
  have hm : m = m' := le_antisymm (not_lt.1 fun hlt => least m' hlt ⟨g', fac'⟩)
    (not_lt.1 fun hlt => least' m hlt ⟨g, fac⟩)
  subst hm
  have : g = g' := (cancel_mono (ιStage A m)).1 (fac.trans fac'.symm)
  subst this
  rfl⟩

/-- The filler determined by any least-stage factorization. -/
noncomputable def fillOf (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} {h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A}
    (L : Least A h) : Δ[n + 1] ⟶ obj A :=
  cellX A L.m ⟨⟨tag, n, i, L.g⟩, least_isNew A h L⟩ ≫ ιStage A (L.m + 1)

lemma fill_eq_fillOf (tag : Fin 3) {n : ℕ} {i : Fin (n + 2)} {h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A}
    (L : Least A h) : fill A tag h = fillOf A tag L := by
  rw [Subsingleton.elim L (least A h)]
  rfl

/-- The least-stage factorization of a horn which is new at stage `m`. -/
noncomputable def leastOfNew (m : ℕ) (hN : (stage A m).New) :
    Least A (hN.1.map ≫ ιStage A m) where
  m := m
  g := hN.1.map
  fac := rfl
  least := by
    rintro m' hm' ⟨g', hg'⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    apply hN.2
    obtain ⟨g'', hg''⟩ : ∃ g'' : (Λ[hN.1.n + 1, hN.1.i] : SSet.{u}) ⟶ X A k,
        g'' ≫ ιStage A k = g' ≫ ιStage A m' :=
      ⟨g' ≫ (diagram A).map (homOfLE (show m' ≤ k by omega)),
        (Category.assoc _ _ _).trans (congrArg (g' ≫ ·) (map_ιStage' A _))⟩
    refine ⟨g'', ?_⟩
    change g'' ≫ incl A k = hN.1.map
    apply (cancel_mono (ιStage A (k + 1))).1
    rw [Category.assoc, incl_ιStage, hg'', hg']

/-- **Intensionality.** The chosen filler of a horn that is new at stage `m` is the simplex
attached for it at that stage. -/
lemma fill_new (m : ℕ) (hN : (stage A m).New) :
    fill A hN.1.tag (hN.1.map ≫ ιStage A m) = cellX A m hN ≫ ιStage A (m + 1) := by
  rw [fill_eq_fillOf A hN.1.tag (leastOfNew A m hN)]
  rfl

end Free

open NaturalCoherence.Triple.Free

variable {A : SSet.{u}}

/-- The stage maps of the strict extension. -/
noncomputable def extStage (K : ChosenKan.{u}) (x : A ⟶ K.X) : ∀ m, X A m ⟶ K.X
  | 0 => x
  | m + 1 => descX A m (extStage K x m)
      (fun h => K.fill h.1.tag (h.1.map ≫ extStage K x m)) (fun h => K.fill_spec h.1.tag _)

lemma extStage_succ (K : ChosenKan.{u}) (x : A ⟶ K.X) (m : ℕ) :
    extStage K x (m + 1) = descX A m (extStage K x m)
      (fun h => K.fill h.1.tag (h.1.map ≫ extStage K x m)) (fun h => K.fill_spec h.1.tag _) := rfl

lemma incl_extStage (K : ChosenKan.{u}) (x : A ⟶ K.X) (m : ℕ) :
    incl A m ≫ extStage K x (m + 1) = extStage K x m := by
  rw [extStage_succ, incl_descX]

/-- The strict extension `x̄ : F A ⟶ K` of `x : A ⟶ U K`. -/
noncomputable def lift (K : ChosenKan.{u}) (x : A ⟶ K.X) : free A ⟶ K where
  hom := descStages A (extStage K x) (incl_extStage K x)
  strict tag {n i} h := by
    have e1 : (free A).fill tag h =
        cellX A (least A h).m (leastNew A tag h) ≫ ιStage A ((least A h).m + 1) := rfl
    rw [e1, Category.assoc, ιStage_descStages, extStage_succ, cellX_descX]
    show K.fill tag ((least A h).g ≫ extStage K x (least A h).m) =
      K.fill tag (h ≫ descStages A (extStage K x) (incl_extStage K x))
    congr 1
    conv_rhs => rw [← (least A h).fac]
    rw [Category.assoc, ιStage_descStages]

@[reassoc (attr := simp)]
lemma unit_lift (K : ChosenKan.{u}) (x : A ⟶ K.X) : unit A ≫ (lift K x).hom = x :=
  ιStage_descStages A (extStage K x) (incl_extStage K x) 0

/-- **Uniqueness of strict extensions.** -/
lemma lift_unique (K : ChosenKan.{u}) (x : A ⟶ K.X) (f : free A ⟶ K)
    (hf : unit A ≫ f.hom = x) : f = lift K x := by
  ext : 1
  apply obj_hom_ext
  intro m
  change ιStage A m ≫ f.hom = ιStage A m ≫ descStages A (extStage K x) (incl_extStage K x)
  rw [ιStage_descStages]
  induction m with
  | zero => exact hf
  | succ m ih =>
    apply X_succ_hom_ext A m
    · rw [incl_ιStage_assoc, ih, incl_extStage]
    · intro hN
      rw [extStage_succ, cellX_descX, ← Category.assoc, ← fill_new,
        show Free.fill A hN.1.tag (hN.1.map ≫ ιStage A m) = (free A).fill hN.1.tag (hN.1.map ≫ ιStage A m) from rfl,
        f.strict, Category.assoc, ih]

lemma hom_ext_of_unit {K : ChosenKan.{u}} {f g : free A ⟶ K}
    (h : unit A ≫ f.hom = unit A ≫ g.hom) : f = g :=
  (lift_unique K _ f h).trans (lift_unique K _ g rfl).symm

/-- **The universal property.** Strict maps `F A ⟶ K` correspond to simplicial maps
`A ⟶ U K` by restriction along the unit. -/
noncomputable def homEquiv (A : SSet.{u}) (K : ChosenKan.{u}) : (free A ⟶ K) ≃ (A ⟶ K.X) where
  toFun f := unit A ≫ f.hom
  invFun x := lift K x
  left_inv f := (lift_unique K _ f rfl).symm
  right_inv x := unit_lift K x

lemma homEquiv_naturality (A : SSet.{u}) (K L : ChosenKan.{u}) (g : K ⟶ L) (h : free A ⟶ K) :
    homEquiv A L (h ≫ g) = homEquiv A K h ≫ ChosenKan.forget.map g := by
  show unit A ≫ (h ≫ g).hom = (unit A ≫ h.hom) ≫ g.hom
  rw [ChosenKan.comp_hom, Category.assoc]

/-- The free functor `F : SSet ⥤ ChosenKan`. -/
noncomputable def freeFunctor : SSet.{u} ⥤ ChosenKan.{u} :=
  Adjunction.leftAdjointOfEquiv (G := ChosenKan.forget) (F_obj := free) homEquiv
    homEquiv_naturality

/-- **The adjunction `F ⊣ U`.** -/
noncomputable def adjunction : freeFunctor.{u} ⊣ ChosenKan.forget.{u} :=
  Adjunction.adjunctionOfEquivLeft _ _

lemma lift_comp_strict {K L : ChosenKan.{u}} (x : A ⟶ K.X) (g : K ⟶ L) :
    lift K x ≫ g = lift L (x ≫ g.hom) :=
  lift_unique L _ _ (by simp)

/-! ### The unit is an anodyne extension -/

section Anodyne

open HomotopicalAlgebra modelCategoryQuillen

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (t : A ⟶ E) (b : (free A).X ⟶ B)
  (w : t ≫ p = unit A ≫ b)

omit [Fibration p] in
lemma liftSq (m : ℕ) (l : { l : X A m ⟶ E // l ≫ p = ιStage A m ≫ b }) (h : (stage A m).New) :
    CommSq (h.1.map ≫ l.1) Λ[h.1.n + 1, h.1.i].ι p (cellX A m h ≫ ιStage A (m + 1) ≫ b) :=
  ⟨by rw [Category.assoc, l.2, horn_cellX_assoc, incl_ιStage_assoc]⟩

/-- Stage-wise lifts against a Kan fibration. -/
noncomputable def liftStage : ∀ m, { l : X A m ⟶ E // l ≫ p = ιStage A m ≫ b }
  | 0 => ⟨t, w⟩
  | m + 1 =>
    ⟨descX A m (liftStage m).1 (fun h => (liftSq p b m (liftStage m) h).lift)
      (fun h => (liftSq p b m (liftStage m) h).fac_left), by
      apply X_succ_hom_ext A m
      · rw [incl_descX_assoc, (liftStage m).2, incl_ιStage_assoc]
      · intro h
        rw [cellX_descX_assoc, (liftSq p b m (liftStage m) h).fac_right]⟩

lemma incl_liftStage (m : ℕ) :
    incl A m ≫ (liftStage p t b w (m + 1)).1 = (liftStage p t b w m).1 :=
  incl_descX A m (liftStage p t b w m).1 (fun h => (liftSq p b m (liftStage p t b w m) h).lift)
    (fun h => (liftSq p b m (liftStage p t b w m) h).fac_left)

/-- **The unit is an anodyne extension**: it has the left lifting property with respect to
every Kan fibration (Mathlib's `SSet.anodyneExtensions`). -/
theorem unit_anodyne (A : SSet.{u}) : anodyneExtensions (unit A) := by
  intro E B p hp
  rw [← HomotopicalAlgebra.fibration_iff] at hp
  refine ⟨fun {t b} sq => ⟨⟨{
    l := descStages A (fun m => (liftStage p t b sq.w m).1) (incl_liftStage p t b sq.w)
    fac_left := ιStage_descStages A _ _ 0
    fac_right := obj_hom_ext A (fun m => by
      rw [ιStage_descStages_assoc]
      exact (liftStage p t b sq.w m).2) }⟩⟩⟩

end Anodyne


instance kanComplex_free (A : SSet.{u}) : KanComplex (free A).X := ChosenKan.kanComplex (free A)

/-- **The bridge.** Only the surjectivity half of weak contractibility, tested against the single
Kan complex `U F A`, is needed: then `U F A ⟶ *` has the right lifting property against all
monomorphisms. -/
theorem isContractibleKan_free_of_surjective
    (h : Function.Surjective (mapπ₀ ((MonoidalClosed.pre (toPt A)).app (free A).X))) :
    IsContractibleKan (free A).X := by
  set R := (free A).X
  obtain ⟨c, hc⟩ := h (π₀.mk (vtx (unit A)))
  induction c using π₀.rec with | mk c₀ =>
  rw [mapπ₀_mk] at hc
  -- the constant endomorphism at the vertex `c₀`
  set constR := ((MonoidalClosed.pre (toPt R)).app R).app _ c₀ with hconstR
  have hρ : mapπ₀ ((MonoidalClosed.pre (unit A)).app R) (π₀.mk constR) =
      mapπ₀ ((MonoidalClosed.pre (unit A)).app R) (π₀.mk (vtx (𝟙 R))) := by
    simp only [mapπ₀_mk, pre_app_vtx, hconstR, ← pre_app_app_comp]
    rw [show unit A ≫ toPt R = toPt A from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact hc
  -- restriction along the anodyne unit is a trivial fibration, hence injective on `π₀`:
  -- the identity of `U F A` is connected to a constant map in `Fun(U F A, U F A)`.
  have hid := mapπ₀_injective_of_rlp _
    (pre_app_rlp_of_anodyne (unit A) (unit_anodyne A)) hρ
  unfold IsContractibleKan
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {b t} sq => ?_⟩
  have hb := congrArg (mapπ₀ ((MonoidalClosed.pre b).app R)) hid
  simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id, hconstR, ← pre_app_app_comp] at hb
  rw [show b ≫ toPt R = ∂Δ[n].ι ≫ toPt Δ[n] from stdSimplex.isTerminalObj₀.hom_ext _ _,
    pre_app_app_comp] at hb
  -- restriction `Fun(Δ[n], R) ⟶ Fun(∂Δ[n], R)` is a Kan fibration: lift the component.
  obtain ⟨v, hv, -⟩ := exists_lift_of_π₀_eq ((MonoidalClosed.pre ∂Δ[n].ι).app R)
    (((MonoidalClosed.pre (toPt Δ[n])).app R).app _ c₀) hb.symm
  have hfac : ∂Δ[n].ι ≫ ev v = b := by
    rw [← ev_pre_app, hv, ev_vtx]
  exact ⟨⟨{ l := ev v, fac_left := hfac, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **Weak contractibility of `A` makes `U F A` a contractible Kan complex.** -/
theorem isContractibleKan_free (hA : WeaklyContractible A) : IsContractibleKan (free A).X :=
  isContractibleKan_free_of_surjective (hA _).2


/-- The comparison on a word spine is natural for maps preserving all three choices. -/
theorem simultaneous {n : ℕ} (hA : WeaklyContractible A)
    (b : (∂Δ[n] : SSet.{u}) ⟶ (free A).X) :
    ∃ F : ∀ K : ChosenKan.{u}, (A ⟶ K.X) → (Δ[n] ⟶ K.X),
      (∀ K x, ∂Δ[n].ι ≫ F K x = b ≫ (lift K x).hom) ∧
      ∀ (K L : ChosenKan.{u}) (f : K ⟶ L) (x : A ⟶ K.X),
        F K x ≫ f.hom = F L (x ≫ f.hom) := by
  have e := isContractibleKan_free hA
  have sq : CommSq b ∂Δ[n].ι (terminal.from (free A).X) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : HasLiftingProperty ∂Δ[n].ι (terminal.from (free A).X) :=
    e _ (show Mono ∂Δ[n].ι by infer_instance)
  refine ⟨fun K x => sq.lift ≫ (lift K x).hom, ?_, ?_⟩
  · intro K x
    rw [← Category.assoc, sq.fac_left]
  · intro K L f x
    rw [Category.assoc, ← ChosenKan.comp_hom, lift_comp_strict]

/-- Direct formulation for a natural family, without assuming that a
representing map into the triply free algebra has been supplied. -/
theorem family {n : ℕ} (hA : WeaklyContractible A)
    (B : ∀ K : ChosenKan.{u}, (A ⟶ K.X) → ((∂Δ[n] : SSet.{u}) ⟶ K.X))
    (hB : ∀ (K L : ChosenKan.{u}) (f : K ⟶ L) (x : A ⟶ K.X),
      B K x ≫ f.hom = B L (x ≫ f.hom)) :
    ∃ F : ∀ K : ChosenKan.{u}, (A ⟶ K.X) → (Δ[n] ⟶ K.X),
      (∀ K x, ∂Δ[n].ι ≫ F K x = B K x) ∧
      ∀ (K L : ChosenKan.{u}) (f : K ⟶ L) (x : A ⟶ K.X),
        F K x ≫ f.hom = F L (x ≫ f.hom) := by
  obtain ⟨F, fac, nat⟩ := simultaneous hA (B (free A) (unit A))
  refine ⟨F, ?_, nat⟩
  intro K x
  rw [fac, hB, unit_lift]
end NaturalCoherence.Triple
