module

public import NaturalCoherence.BasedSphereExamples
public import NaturalCoherence.SphereModelAnodyne
public import AutomaticCoherence.MainTheorem

@[expose] public section


/-!
# The based-vertex subcomplex of a connected Kan complex is a deformation retract

For a Kan complex `Y` with a vertex `y₀` such that every vertex of `Y` is the target of an edge
starting at `y₀`, the inclusion `(basedSubcomplex y₀).ι` of the based-vertex subcomplex
(`NaturalCoherence.BasedSubcomplex`) is a simplicial homotopy equivalence
(`basedSubcomplex_ι_isHomotopyEquivalence`), hence induces isomorphisms on simplicial homology
with arbitrary coefficients (`isIso_homologyMap_basedSubcomplex_ι`).

The proof is direct. Choose for every vertex `v` an edge `e v : y₀ ⟶ v`. These edges and the
identity of `Y` define a map on the subcomplex `Y ⊗ {1} ∪ Y₀ ⊗ Δ[1]` of `Y ⊗ Δ[1]`, where
`Y₀ = vertexSubcomplex Y` is the subcomplex of totally degenerate simplices. The inclusion of this
subcomplex is anodyne (Mathlib's `anodyneExtensions_unionProd_ι`), so the map extends to a
homotopy `h : Y ⊗ Δ[1] ⟶ Y` ending at the identity. Its start `ι₀ ≫ h` sends every vertex to
`y₀`, so it factors through the based subcomplex: this is the retraction `r`. The restriction of
`h` to `K ⊗ Δ[1]` has all its vertices at `y₀`, so it is a homotopy inside `K` from `ι ≫ r` to the
identity.

For a path connected space `T` the hypothesis holds for `Sing T` (paths are singular edges); this
applies to all the spheres `Sph n` (`n ≥ 0`, i.e. `Sⁿ⁺¹`), in particular to `K(S²)` and `K(S³)`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory HomotopicalAlgebra Opposite

universe u

namespace NaturalCoherence

namespace Based

open modelCategoryQuillen

variable {Y : SSet.{u}}

/-! ### Simplex-category preliminaries -/

lemma toZero_ext {a : SimplexCategory} (f g : a ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma hom_zero_one_of_zero (f : ⦋0⦌ ⟶ ⦋1⦌) (h : f.toOrderHom 0 = (0 : Fin 2)) :
    f = SimplexCategory.δ 1 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact h

lemma hom_zero_one_of_one (f : ⦋0⦌ ⟶ ⦋1⦌) (h : f.toOrderHom 0 = (1 : Fin 2)) :
    f = SimplexCategory.δ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact h

lemma const_one_eq (a : SimplexCategory) :
    SimplexCategory.const a ⦋1⦌ 1 = SimplexCategory.const a ⦋0⦌ 0 ≫ SimplexCategory.δ 0 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- A simplex of the horn `Λ[1, 1]` (the vertex `1` of `Δ[1]`) is constant at `1`. -/
lemma objEquiv_of_mem_horn {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj n)
    (ht : t ∈ (horn.{u} 1 1).obj n) :
    stdSimplex.objEquiv t = SimplexCategory.const n.unop ⦋1⦌ 1 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  by_contra hk
  have h0 : (stdSimplex.objEquiv t).toOrderHom k = (0 : Fin 2) := by
    rcases fin_two_cases ((stdSimplex.objEquiv t).toOrderHom k) with h | h
    · exact h
    · exact (hk h).elim
  refine (mem_horn_iff 1 t).1 ht ?_
  ext j
  simp only [Set.mem_univ, iff_true]
  rcases fin_two_cases j with rfl | rfl
  · exact Or.inl ⟨k, h0⟩
  · exact Or.inr rfl

/-! ### The subcomplex of totally degenerate simplices -/

/-- The initial vertex of a simplex. -/
def vtx₀ {n : SimplexCategoryᵒᵖ} (s : Y.obj n) : Y _⦋0⦌ :=
  Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s

/-- The totally degenerate simplex at a vertex. -/
def degAt (n : SimplexCategoryᵒᵖ) (v : Y _⦋0⦌) : Y.obj n :=
  Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v

lemma vtx₀_degAt (n : SimplexCategoryᵒᵖ) (v : Y _⦋0⦌) : vtx₀ (degAt n v) = v := by
  unfold vtx₀ degAt
  rw [← Functor.map_comp_apply, ← op_comp,
    toZero_ext (SimplexCategory.const ⦋0⦌ n.unop 0 ≫ SimplexCategory.const n.unop ⦋0⦌ 0) (𝟙 _),
    op_id, Functor.map_id_apply]

lemma map_degAt {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (v : Y _⦋0⦌) :
    Y.map θ (degAt n v) = degAt m v := by
  unfold degAt
  rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp,
    toZero_ext (θ.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0)
      (SimplexCategory.const m.unop ⦋0⦌ 0)]

lemma vtx₀_zero (v : Y _⦋0⦌) : vtx₀ v = v := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [toZero_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

lemma degAt_zero (v : Y _⦋0⦌) : degAt (op ⦋0⦌) v = v := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [toZero_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

variable (Y) in
/-- The subcomplex of totally degenerate simplices (the `0`-skeleton). -/
def vertexSubcomplex : Y.Subcomplex where
  obj n := {s | degAt n (vtx₀ s) = s}
  map {n m} θ s hs := by
    have hs' : degAt n (vtx₀ s) = s := hs
    have e : Y.map θ s = degAt m (vtx₀ s) := by rw [← map_degAt θ, hs']
    change degAt m (vtx₀ (Y.map θ s)) = Y.map θ s
    rw [e, vtx₀_degAt]

lemma vtx₀_map_of_mem {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {s : Y.obj n}
    (hs : s ∈ (vertexSubcomplex Y).obj n) : vtx₀ (Y.map θ s) = vtx₀ s := by
  have hs' : degAt n (vtx₀ s) = s := hs
  have e : Y.map θ s = degAt m (vtx₀ s) := by rw [← map_degAt θ, hs']
  rw [e, vtx₀_degAt]

lemma zero_mem_vertexSubcomplex (v : Y _⦋0⦌) : v ∈ (vertexSubcomplex Y).obj (op ⦋0⦌) := by
  change degAt (op ⦋0⦌) (vtx₀ v) = v
  rw [vtx₀_zero, degAt_zero]

/-! ### The partial homotopy -/

/-- The simplex of the chosen edge at the initial vertex of `s`, along `t : Δ[1]ₙ`. -/
def edgeAt (e : Y _⦋0⦌ → Y _⦋1⦌) {n : SimplexCategoryᵒᵖ} (s : Y.obj n)
    (t : (Δ[1] : SSet.{u}).obj n) : Y.obj n :=
  Y.map (stdSimplex.objEquiv t).op (e (vtx₀ s))

lemma edgeAt_map (e : Y _⦋0⦌ → Y _⦋1⦌) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {s : Y.obj n}
    (hs : s ∈ (vertexSubcomplex Y).obj n) (t : (Δ[1] : SSet.{u}).obj n) :
    edgeAt e (Y.map θ s) ((Δ[1] : SSet.{u}).map θ t) = Y.map θ (edgeAt e s t) := by
  unfold edgeAt
  rw [vtx₀_map_of_mem θ hs, ← Functor.map_comp_apply]
  rfl

lemma edgeAt_of_mem_horn (e : Y _⦋0⦌ → Y _⦋1⦌) (he₀ : ∀ v, Y.δ 0 (e v) = v)
    {n : SimplexCategoryᵒᵖ} {s : Y.obj n} (hs : s ∈ (vertexSubcomplex Y).obj n)
    {t : (Δ[1] : SSet.{u}).obj n} (ht : t ∈ (horn.{u} 1 1).obj n) : edgeAt e s t = s := by
  have hs' : degAt n (vtx₀ s) = s := hs
  unfold edgeAt
  rw [objEquiv_of_mem_horn t ht, const_one_eq, op_comp, Functor.map_comp_apply]
  refine Eq.trans ?_ hs'
  exact congrArg (Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) (he₀ (vtx₀ s))

open Classical in
/-- The values of the partial homotopy: the chosen edges on totally degenerate simplices, and the
identity elsewhere (i.e. at time `1`). -/
noncomputable def partialFun (e : Y _⦋0⦌ → Y _⦋1⦌) {n : SimplexCategoryᵒᵖ}
    (x : (Y ⊗ Δ[1]).obj n) : Y.obj n :=
  if x.1 ∈ (vertexSubcomplex Y).obj n then edgeAt e x.1 x.2 else x.1

lemma partialFun_of_mem (e : Y _⦋0⦌ → Y _⦋1⦌) {n : SimplexCategoryᵒᵖ}
    (x : (Y ⊗ Δ[1]).obj n) (hx : x.1 ∈ (vertexSubcomplex Y).obj n) :
    partialFun e x = edgeAt e x.1 x.2 := by
  unfold partialFun
  split_ifs
  rfl

lemma partialFun_of_mem_horn (e : Y _⦋0⦌ → Y _⦋1⦌) (he₀ : ∀ v, Y.δ 0 (e v) = v)
    {n : SimplexCategoryᵒᵖ} (x : (Y ⊗ Δ[1]).obj n) (hx : x.2 ∈ (horn.{u} 1 1).obj n) :
    partialFun e x = x.1 := by
  unfold partialFun
  split_ifs with h
  · exact edgeAt_of_mem_horn e he₀ h hx
  · rfl

lemma partialFun_map (e : Y _⦋0⦌ → Y _⦋1⦌) (he₀ : ∀ v, Y.δ 0 (e v) = v)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (Y ⊗ Δ[1]).obj n)
    (hx : x ∈ ((vertexSubcomplex Y).unionProd (horn.{u} 1 1)).obj n) :
    partialFun e ((Y ⊗ Δ[1]).map θ x) = Y.map θ (partialFun e x) := by
  by_cases h : x.1 ∈ (vertexSubcomplex Y).obj n
  · rw [partialFun_of_mem e x h,
      partialFun_of_mem e ((Y ⊗ Δ[1]).map θ x) ((vertexSubcomplex Y).map θ h)]
    exact edgeAt_map e θ h x.2
  · have ht : x.2 ∈ (horn.{u} 1 1).obj n := by
      rcases hx with ⟨-, ht⟩ | ⟨hs, -⟩
      · exact ht
      · exact (h hs).elim
    rw [partialFun_of_mem_horn e he₀ x ht,
      partialFun_of_mem_horn e he₀ ((Y ⊗ Δ[1]).map θ x) ((horn.{u} 1 1).map θ ht)]
    rfl

/-- The partial homotopy on `Y ⊗ {1} ∪ Y₀ ⊗ Δ[1]`. -/
noncomputable def partialMap (e : Y _⦋0⦌ → Y _⦋1⦌) (he₀ : ∀ v, Y.δ 0 (e v) = v) :
    (((vertexSubcomplex Y).unionProd (horn.{u} 1 1) : (Y ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ Y where
  app n := ↾fun x => partialFun e x.1
  naturality n m θ := by
    ext x
    exact partialFun_map e he₀ θ x.1 x.2

/-- The partial homotopy extends to a homotopy, since `Y` is a Kan complex. -/
theorem exists_extension_partialMap [KanComplex Y] (e : Y _⦋0⦌ → Y _⦋1⦌)
    (he₀ : ∀ v, Y.δ 0 (e v) = v) :
    ∃ h : Y ⊗ Δ[1] ⟶ Y,
      ((vertexSubcomplex Y).unionProd (horn.{u} 1 1)).ι ≫ h = partialMap e he₀ := by
  have hfib : fibrations SSet.{u} (terminal.from Y) := by
    have : IsFibrant Y := (inferInstance : KanComplex Y)
    rw [isFibrant_iff] at this
    exact mem_fibrations _
  have han : anodyneExtensions ((vertexSubcomplex Y).unionProd (horn.{u} 1 1)).ι :=
    anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι (n := 1) 1)
  have := han _ hfib
  have sq : CommSq (partialMap e he₀) ((vertexSubcomplex Y).unionProd (horn.{u} 1 1)).ι
      (terminal.from Y) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-! ### The deformation retraction -/

/-- **The based-vertex subcomplex of a connected Kan complex is a deformation retract.** If
every vertex of the Kan complex `Y` is the target of an edge from `y₀`, the inclusion of the
based-vertex subcomplex is a simplicial homotopy equivalence. -/
theorem basedSubcomplex_ι_isHomotopyEquivalence [KanComplex Y] (y₀ : Y _⦋0⦌)
    (hconn : ∀ y : Y _⦋0⦌, ∃ e : Y _⦋1⦌, Y.δ 1 e = y₀ ∧ Y.δ 0 e = y) :
    SSet.IsHomotopyEquivalence (basedSubcomplex y₀).ι := by
  choose e he₁ he₀ using hconn
  obtain ⟨h, hfac⟩ := exists_extension_partialMap e he₀
  -- values of `h` on the subcomplex
  have hval : ∀ {n : SimplexCategoryᵒᵖ} (x : (Y ⊗ Δ[1]).obj n)
      (hx : x ∈ ((vertexSubcomplex Y).unionProd (horn.{u} 1 1)).obj n),
      h.app n x = partialFun e x := fun {n} x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hfac n) ⟨x, hx⟩
  have hB : ∀ {n : SimplexCategoryᵒᵖ} (x : (Y ⊗ Δ[1]).obj n)
      (hx : x.1 ∈ (vertexSubcomplex Y).obj n), h.app n x = edgeAt e x.1 x.2 := fun {n} x hx => by
    rw [hval x (Or.inr ⟨hx, Set.mem_univ _⟩), partialFun_of_mem e x hx]
  have hΛ : ∀ {n : SimplexCategoryᵒᵖ} (x : (Y ⊗ Δ[1]).obj n)
      (hx : x.2 ∈ (horn.{u} 1 1).obj n), h.app n x = x.1 := fun {n} x hx => by
    rw [hval x (Or.inl ⟨Set.mem_univ _, hx⟩), partialFun_of_mem_horn e he₀ x hx]
  -- the end of the homotopy is the identity
  have h1 : ι₁ ≫ h = 𝟙 Y := by
    ext n s
    refine hΛ (ι₁.app n s) ?_
    refine (mem_horn_iff 1 _).2 fun heq => ?_
    have h0 : (0 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := Set.mem_univ _
    rw [← heq] at h0
    rcases h0 with ⟨k, hk⟩ | h0
    · exact absurd hk (show (1 : Fin 2) ≠ 0 by decide)
    · exact absurd h0 (show (0 : Fin 2) ≠ 1 by decide)
  -- vertices over `y₀` stay at `y₀`
  have hvert : ∀ x : (Y ⊗ Δ[1]).obj (op ⦋0⦌), x.1 = y₀ → h.app _ x = y₀ := fun x hx => by
    rw [hB x (zero_mem_vertexSubcomplex x.1)]
    unfold edgeAt
    rw [vtx₀_zero, hx]
    rcases fin_two_cases ((stdSimplex.objEquiv x.2).toOrderHom 0) with h0 | h0
    · rw [hom_zero_one_of_zero _ h0]
      exact he₁ y₀
    · rw [hom_zero_one_of_one _ h0]
      exact (he₀ y₀)
  -- the start of the homotopy sends every vertex to `y₀`
  have h0v : ∀ v : Y _⦋0⦌, (ι₀ ≫ h).app _ v = y₀ := fun v => by
    change h.app _ (ι₀.app _ v) = y₀
    rw [hB _ (zero_mem_vertexSubcomplex v)]
    unfold edgeAt
    rw [hom_zero_one_of_zero (stdSimplex.objEquiv (ι₀.app (op ⦋0⦌) v).2) rfl]
    change Y.δ 1 (e (vtx₀ v)) = y₀
    exact he₁ _
  have hρ : Subcomplex.range (ι₀ ≫ h) ≤ basedSubcomplex y₀ := by
    rintro k _ ⟨s, rfl⟩ j
    change Y.map _ ((ι₀ ≫ h).app k s) = y₀
    rw [← ConcreteCategory.comp_apply, ← (ι₀ ≫ h).naturality, ConcreteCategory.comp_apply]
    exact h0v _
  have hK : Subcomplex.range ((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h) ≤ basedSubcomplex y₀ := by
    rintro k _ ⟨s, rfl⟩ j
    change Y.map _ (((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h).app k s) = y₀
    rw [← ConcreteCategory.comp_apply, ← ((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h).naturality,
      ConcreteCategory.comp_apply]
    exact hvert _ (s.1.2 j)
  refine ⟨Subcomplex.lift (ι₀ ≫ h) hρ, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := Subcomplex.lift ((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h) hK
        h₀ := by
          change ι₀ ≫ Subcomplex.lift ((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h) hK =
            (basedSubcomplex y₀).ι ≫ Subcomplex.lift (ι₀ ≫ h) hρ
          rw [← cancel_mono (basedSubcomplex y₀).ι]
          rfl
        h₁ := by
          change ι₁ ≫ Subcomplex.lift ((basedSubcomplex y₀).ι ▷ Δ[1] ≫ h) hK = 𝟙 _
          rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, Subcomplex.lift_ι,
            ← Category.assoc, ι₁_comp, Category.assoc, h1, Category.comp_id, Category.id_comp]
        rel := by
          ext n ⟨⟨_, h⟩, _⟩
          exact h.elim }
  · exact
      { h := h
        h₀ := rfl
        h₁ := h1
        rel := by
          ext n ⟨⟨_, h⟩, _⟩
          exact h.elim }

/-- A simplicial homotopy equivalence induces isomorphisms on simplicial homology. -/
theorem isIso_homologyMap_of_isHomotopyEquivalence {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] {X Z : SSet.{u}} {f : X ⟶ Z}
    (hf : SSet.IsHomotopyEquivalence f) (R : C) (d : ℕ) : IsIso (SSet.homologyMap f R d) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := hf
  exact ⟨⟨SSet.homologyMap g R d, by
    rw [← SSet.homologyMap_comp, h₁.congr_homologyMap]; exact SSet.homologyMap_id .., by
    rw [← SSet.homologyMap_comp, h₂.congr_homologyMap]; exact SSet.homologyMap_id ..⟩⟩

/-- **The inclusion of the based-vertex subcomplex of a connected Kan complex induces
isomorphisms on simplicial homology**, in all degrees and with all coefficients. -/
theorem isIso_homologyMap_basedSubcomplex_ι {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] [KanComplex Y] (y₀ : Y _⦋0⦌)
    (hconn : ∀ y : Y _⦋0⦌, ∃ e : Y _⦋1⦌, Y.δ 1 e = y₀ ∧ Y.δ 0 e = y) (R : C) (d : ℕ) :
    IsIso (SSet.homologyMap (basedSubcomplex y₀).ι R d) :=
  isIso_homologyMap_of_isHomotopyEquivalence (basedSubcomplex_ι_isHomotopyEquivalence y₀ hconn) R d

end Based

/-! ## Singular complexes of path connected spaces, and spheres -/

namespace BasedSingularHomology

open Based Geometric TopCat ActualSpheres BasedSphereExamples

/-- In the singular complex of a path connected space every vertex is the target of an edge from
the base vertex. -/
theorem exists_edge_of_pathConnected (T : TopCat.{u}) [PathConnectedSpace T] (t₀ : T)
    (y : (toSSet.obj T) _⦋0⦌) :
    ∃ e : (toSSet.obj T) _⦋1⦌, (toSSet.obj T).δ 1 e = pt t₀ ∧ (toSSet.obj T).δ 0 e = y := by
  let p : _root_.Path t₀ (toSSetObj₀Equiv y) := (PathConnectedSpace.joined _ _).somePath
  let ed : SSet.Edge (toSSetObj₀Equiv.symm t₀) (toSSetObj₀Equiv.symm (toSSetObj₀Equiv y)) :=
    toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm p)
  refine ⟨ed.edge, ed.src_eq, ?_⟩
  rw [ed.tgt_eq, Equiv.symm_apply_apply]

/-- For a path connected space `T`, the inclusion `S(T, t₀) ⟶ Sing T` of the based-vertex
singular complex is a simplicial homotopy equivalence. -/
theorem basedSingular_ι_isHomotopyEquivalence (T : TopCat.{u}) [PathConnectedSpace T] (t₀ : T) :
    SSet.IsHomotopyEquivalence (basedSubcomplex (pt t₀)).ι :=
  basedSubcomplex_ι_isHomotopyEquivalence (pt t₀) (exists_edge_of_pathConnected T t₀)

/-- For a path connected space `T`, the inclusion `S(T, t₀) ⟶ Sing T` induces isomorphisms on
simplicial homology, in all degrees and with all coefficients. -/
theorem isIso_homologyMap_basedSingular_ι {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] (T : TopCat.{u}) [PathConnectedSpace T]
    (t₀ : T) (R : C) (d : ℕ) :
    IsIso (SSet.homologyMap (basedSubcomplex (pt t₀)).ι R d) :=
  isIso_homologyMap_of_isHomotopyEquivalence (basedSingular_ι_isHomotopyEquivalence T t₀) R d

/-- The spheres `Sph n = Sⁿ⁺¹` are path connected. -/
instance pathConnectedSpace_Sph (n : ℕ) : PathConnectedSpace (SphereQuotient.Sph n) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_sphere ?_ _ zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < n + 2)

instance pathConnectedSpace_SphT (n : ℕ) : PathConnectedSpace (SphT n) :=
  pathConnectedSpace_Sph n

/-- `K(Sⁿ⁺¹) ⟶ Sing Sⁿ⁺¹` is a simplicial homotopy equivalence. -/
theorem K_Sph_ι_isHomotopyEquivalence (n : ℕ) :
    SSet.IsHomotopyEquivalence
      (basedSubcomplex (pt (T := SphT n) (SphereQuotient.south n))).ι :=
  basedSingular_ι_isHomotopyEquivalence (SphT n) (SphereQuotient.south n)

/-- `K(Sⁿ⁺¹) ⟶ Sing Sⁿ⁺¹` induces isomorphisms on simplicial homology with all coefficients. -/
theorem isIso_homologyMap_K_Sph_ι {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{0} C] [CategoryWithHomology C] (n : ℕ) (R : C) (d : ℕ) :
    IsIso (SSet.homologyMap
      (basedSubcomplex (pt (T := SphT n) (SphereQuotient.south n))).ι R d) :=
  isIso_homologyMap_basedSingular_ι (SphT n) (SphereQuotient.south n) R d

/-- The inclusion `K(S²) ⟶ Sing S²`. -/
noncomputable abbrev KS_ι : KS ⟶ toSSet.obj (SphT 1) :=
  (basedSubcomplex (pt (T := SphT 1) (SphereQuotient.south 1))).ι

/-- The inclusion `K(S³) ⟶ Sing S³`. -/
noncomputable abbrev KS3_ι : KS3 ⟶ toSSet.obj (SphT 2) :=
  (basedSubcomplex (pt (T := SphT 2) (SphereQuotient.south 2))).ι

/-- `K(S²) ⟶ Sing S²` induces isomorphisms on simplicial homology with all coefficients. -/
theorem isIso_homologyMap_KS_ι' {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{0} C] [CategoryWithHomology C] (R : C) (d : ℕ) :
    IsIso (SSet.homologyMap KS_ι R d) :=
  isIso_homologyMap_K_Sph_ι 1 R d

/-- `K(S³) ⟶ Sing S³` induces isomorphisms on simplicial homology with all coefficients. -/
theorem isIso_homologyMap_KS3_ι' {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{0} C] [CategoryWithHomology C] (R : C) (d : ℕ) :
    IsIso (SSet.homologyMap KS3_ι R d) :=
  isIso_homologyMap_K_Sph_ι 2 R d

/-- **`H_d(K(S²); ℤ) ≅ H_d(Sing S²; ℤ)`** through the inclusion. -/
theorem isIso_homologyMap_KS_ι (d : ℕ) :
    IsIso (SSet.homologyMap KS_ι SphereModel.Zc d) :=
  isIso_homologyMap_KS_ι' _ d

/-- **`H_d(K(S³); ℤ) ≅ H_d(Sing S³; ℤ)`** through the inclusion. -/
theorem isIso_homologyMap_KS3_ι (d : ℕ) :
    IsIso (SSet.homologyMap KS3_ι SphereModel.Zc d) :=
  isIso_homologyMap_KS3_ι' _ d

end BasedSingularHomology

end NaturalCoherence
