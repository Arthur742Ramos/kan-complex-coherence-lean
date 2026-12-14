module

public import NaturalCoherence.PresheafKleisli
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.WithTerminal.Basic

@[expose] public section


/-!
# The pseudofunctor nerve of a monoidal category, and the Kleisli construction at the point

`PresheafKleisli.lean` proves that a simplicial set `K` with a vertex `t` does not have
empty-or-contractible left mapping spaces *provided* a structure
`KleisliDiscreteComparison K t` is given; no instance of that structure is constructed there.
This file constructs an actual simplicial set with such a structure.

## The object

Let `𝒞` be a monoidal category (`𝒞 : Type (u + 1)` with `u`-small hom sets). Write
`B(Core 𝒞, ⊗)` for the one-object bicategory whose `1`-cells are the objects of `𝒞`, whose
composition of `1`-cells is `⊗` (`g ∘ f = g ⊗ f`), and whose `2`-cells are the **isomorphisms**
of `𝒞`. When `𝒞` is a category of spaces with the cartesian product, this is the full
sub-bicategory on the terminal category `*` of the Kleisli bicategory of the space-valued
presheaf construction: `Map_Kl(*, *) = core Fun(*, P(*)) = core(Spaces)`, and Kleisli
composition of `X, Y ∈ P(*) = Spaces` is `X × Y`.

* `UPF W 𝒞` (for a category `W`): an *unbiased pseudofunctor* `W → B(Core 𝒞, ⊗)`. It consists of
  - an object `obj f : 𝒞` for **every** morphism `f` of `W` (identities included: the
    pseudofunctor is not required to be normal);
  - a compositor `comp f g h e : obj h ≅ obj g ⊗ obj f` for every commutative triangle
    `e : f ≫ g = h` of `W`;
  - a unitor `unit f e : obj f ≅ 𝟙_ 𝒞` for every endomorphism with `e : f = 𝟙 a`;
  - the two unit laws `comp (𝟙) g g = ρ⁻¹ ≫ (obj g ◁ unit⁻¹)`, `comp f (𝟙) f = λ⁻¹ ≫ (unit⁻¹ ▷ obj f)`;
  - the cocycle law for every commutative tetrahedron:
    `comp f (g ≫ k) ≫ (comp g k ▷ obj f) = comp (f ≫ g) k ≫ (obj k ◁ comp f g) ≫ α⁻¹`.

  Since `B(Core 𝒞, ⊗)` has one object, this is exactly the data and axioms of a pseudofunctor
  (homomorphism of bicategories with invertible constraints) from the locally discrete
  bicategory on `W` to `B(Core 𝒞, ⊗)`. Indexing compositors by triangles `f ≫ g = h` (instead
  of composable pairs) and unitors by `f = 𝟙` avoids all transports: restriction
  `UPF.precomp : UPF W 𝒞 → (W' ⥤ W) → UPF W' 𝒞` is given by reindexing every field, and is
  strictly functorial by `rfl` (`precomp_functor_id`, `precomp_functor_comp`).
* `KleisliNerve 𝒞 : SSet.{u + 1}`: the `n`-simplices are `UPF (Fin (n + 1)) 𝒞`, the structure maps
  are `precomp` along monotone maps. This is the **unnormalised pseudofunctor nerve** of
  `B(Core 𝒞, ⊗)`: `(KleisliNerve 𝒞)_n = PsFun([n], B(Core 𝒞, ⊗))` (pseudofunctors with strict
  identity on the unique object). Its subcomplex of normal (strictly unital, `obj (𝟙) = 𝟙_`,
  `unit = refl`) pseudofunctors is the Duskin nerve of the `(2,1)`-category `B(Core 𝒞, ⊗)`; the
  unnormalised version is used because it makes no demand of strict unit equalities. Concretely
  a `1`-simplex contains an object of `𝒞`, a `2`-simplex contains an isomorphism
  `X₀₂ ≅ X₁₂ ⊗ X₀₁`, and `3`-simplices are subject to the cocycle condition.
* `pt 𝒞`: the vertex given by the trivial pseudofunctor `UPF.triv` (constant at `𝟙_ 𝒞`).
* `UPF.nerveMap Ψ : nerve W ⟶ KleisliNerve 𝒞` for `Ψ : UPF W 𝒞`.

## The comparison, constructed

* `UPF.coneFunctor`: if a pseudofunctor `z` on `V` restricts to the trivial one along
  `S : W ⥤ V`, and `c` is a cone over `S`, then `w ↦ z (c w)` is a functor `W ⥤ Core 𝒞`
  (functoriality is the unit and cocycle laws).
* `UPF.coneUPF 𝒞 : UPF (WithInitial (Core 𝒞)) 𝒞`: `star ⟶ X ↦ X`, everything else `↦ 𝟙_`;
  `cone b : Fin (n + 2) ⥤ WithInitial C` the left cone of a chain `b : Fin (n + 1) ⥤ C`.
* `inclCore 𝒞 : nerve (Core 𝒞) ⟶ LMap (KleisliNerve 𝒞) pt pt` and
  `truncCore 𝒞 : LMap (KleisliNerve 𝒞) pt pt ⟶ nerve (Core 𝒞)` with
  `inclCore_truncCore : inclCore 𝒞 ≫ truncCore 𝒞 = 𝟙 _`: the nerve of the groupoid `Core 𝒞` is a
  strict retract of the left mapping space `Hom^L(pt, pt)`. (`LMap` is the left mapping space of
  `QuasiCore`.)
* `kleisliDiscreteComparison D G : KleisliDiscreteComparison (KleisliNerve 𝒞) (pt 𝒞)` for
  functors `D : Type u ⥤ 𝒞`, `G : 𝒞 ⥤ Type u` with `D ⋙ G` faithful: here
  `incl = nerveMap D.core ≫ inclCore 𝒞`, `trunc = truncCore 𝒞 ≫ nerveMap G.core` and the composite
  is the nerve of the faithful functor `(D ⋙ G).core`.
* `not_emptyOrContractibleMaps_kleisliNerve`, `lmap_pt_not_emptyOrContractible`:
  consequently `KleisliNerve 𝒞` does not have empty-or-contractible mapping spaces.

## Scope

`KleisliNerve 𝒞` is a strict `(2,1)`-categorical model (one object, the objects of `𝒞` as
`1`-morphisms, isomorphisms of `𝒞` as `2`-morphisms, nothing above). It is not the Kleisli
`∞`-category of the space-valued presheaf monad: it only has the object `*`, and its mapping
space is the `1`-type `N(Core 𝒞)`, not the full `∞`-groupoid `core(Spaces)`. Also, it is not
proved here that `KleisliNerve 𝒞` is a quasicategory, nor that `truncCore` is an equivalence.
-/

open CategoryTheory Simplicial SSet Opposite MonoidalCategory

universe u v w

namespace NaturalCoherence.KleisliNerve

open QuasiCore PresheafKleisli

/-! ### Unbiased pseudofunctors into a monoidal category -/

/-- An *unbiased (normal-form-free) pseudofunctor* from a category `W` to the one-object
bicategory `B(Core 𝒞, ⊗)` of a monoidal category `𝒞`, all of whose `2`-cells are invertible. -/
structure UPF (W : Type w) [Category.{v} W] (𝒞 : Type (u + 1)) [Category.{u} 𝒞]
    [MonoidalCategory 𝒞] where
  /-- The `1`-cell of `B𝒞` (an object of `𝒞`) assigned to a morphism of `W`. -/
  obj : ∀ {a b : W}, (a ⟶ b) → 𝒞
  /-- The compositor, indexed by commutative triangles `f ≫ g = h`. -/
  comp : ∀ {a b c : W} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c), f ≫ g = h → (obj h ≅ obj g ⊗ obj f)
  /-- The unitor, indexed by endomorphisms equal to the identity. -/
  unit : ∀ {a : W} (f : a ⟶ a), f = 𝟙 a → (obj f ≅ 𝟙_ 𝒞)
  /-- Unit law for an identity composed first. -/
  comp_unit_left : ∀ {a b : W} (f : a ⟶ a) (g : a ⟶ b) (hf : f = 𝟙 a),
    (comp f g g (by rw [hf, Category.id_comp])).hom =
      (ρ_ (obj g)).inv ≫ (obj g ◁ (unit f hf).inv)
  /-- Unit law for an identity composed last. -/
  comp_unit_right : ∀ {a b : W} (f : a ⟶ b) (g : b ⟶ b) (hg : g = 𝟙 b),
    (comp f g f (by rw [hg, Category.comp_id])).hom =
      (λ_ (obj f)).inv ≫ ((unit g hg).inv ▷ obj f)
  /-- The cocycle (associativity) condition, indexed by commutative tetrahedra. -/
  assoc : ∀ {a b c d : W} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (fg : a ⟶ c) (gk : b ⟶ d)
    (fgk : a ⟶ d) (h₁ : f ≫ g = fg) (h₂ : g ≫ k = gk) (h₃ : fg ≫ k = fgk) (h₄ : f ≫ gk = fgk),
    (comp f gk fgk h₄).hom ≫ ((comp g k gk h₂).hom ▷ obj f) =
      (comp fg k fgk h₃).hom ≫ (obj k ◁ (comp f g fg h₁).hom) ≫ (α_ _ _ _).inv

namespace UPF

variable {W : Type w} [Category.{v} W] {W' : Type*} [Category W'] {W'' : Type*} [Category W'']
  {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [MonoidalCategory 𝒞]

/-- Restriction of an unbiased pseudofunctor along a functor. All fields are given by
reindexing, so that this operation is strictly functorial, definitionally. -/
@[simps]
def precomp (Ψ : UPF W 𝒞) (F : W' ⥤ W) : UPF W' 𝒞 where
  obj f := Ψ.obj (F.map f)
  comp f g h e := Ψ.comp (F.map f) (F.map g) (F.map h) (by rw [← e, F.map_comp])
  unit f hf := Ψ.unit (F.map f) (by rw [hf, F.map_id])
  comp_unit_left f g hf := Ψ.comp_unit_left (F.map f) (F.map g) (by rw [hf, F.map_id])
  comp_unit_right f g hg := Ψ.comp_unit_right (F.map f) (F.map g) (by rw [hg, F.map_id])
  assoc f g k fg gk fgk h₁ h₂ h₃ h₄ := Ψ.assoc (F.map f) (F.map g) (F.map k) (F.map fg)
    (F.map gk) (F.map fgk) (by rw [← h₁, F.map_comp]) (by rw [← h₂, F.map_comp])
    (by rw [← h₃, F.map_comp]) (by rw [← h₄, F.map_comp])

lemma precomp_functor_id (Ψ : UPF W 𝒞) : Ψ.precomp (𝟭 W) = Ψ := rfl

lemma precomp_functor_comp (Ψ : UPF W 𝒞) (F : W' ⥤ W) (G : W'' ⥤ W') :
    Ψ.precomp (G ⋙ F) = (Ψ.precomp F).precomp G := rfl

variable (W 𝒞) in
/-- The trivial pseudofunctor: constant at the unit object. -/
def triv : UPF W 𝒞 where
  obj _ := 𝟙_ 𝒞
  comp _ _ _ _ := (λ_ (𝟙_ 𝒞)).symm
  unit _ _ := Iso.refl _
  comp_unit_left _ _ _ := by simp [unitors_inv_equal]
  comp_unit_right _ _ _ := by simp
  assoc _ _ _ _ _ _ _ _ _ _ := by
    simp [unitors_inv_equal]

lemma triv_precomp (F : W' ⥤ W) : (triv W 𝒞).precomp F = triv W' 𝒞 := rfl

lemma comp_hom_of_eq {Ψ Ψ' : UPF W 𝒞} (h : Ψ = Ψ') {a b c : W} (f : a ⟶ b) (g : b ⟶ c)
    (k : a ⟶ c) (e : f ≫ g = k) :
    (Ψ.comp f g k e).hom =
      eqToHom (by rw [h]) ≫ (Ψ'.comp f g k e).hom ≫ eqToHom (by rw [h]) := by
  subst h; simp

lemma unit_hom_of_eq {Ψ Ψ' : UPF W 𝒞} (h : Ψ = Ψ') {a : W} (f : a ⟶ a) (hf : f = 𝟙 a) :
    (Ψ.unit f hf).hom = eqToHom (by rw [h]) ≫ (Ψ'.unit f hf).hom := by
  subst h; simp

/-! ### The functor to the core extracted from a cone-shaped pseudofunctor -/

lemma cone_key {A A' A'' Xf Xg Xfg : 𝒞} (mf : A' ⟶ Xf ⊗ A) (mg : A'' ⟶ Xg ⊗ A')
    (mfg : A'' ⟶ Xfg ⊗ A) (μ : Xfg ⟶ Xg ⊗ Xf) (hf : Xf = 𝟙_ 𝒞) (hg : Xg = 𝟙_ 𝒞)
    (hfg : Xfg = 𝟙_ 𝒞)
    (hμ : μ = eqToHom hfg ≫ (λ_ (𝟙_ 𝒞)).inv ≫ eqToHom (by rw [hf, hg]))
    (assoc : mfg ≫ (μ ▷ A) = mg ≫ (Xg ◁ mf) ≫ (α_ _ _ _).inv) :
    mfg ≫ (eqToHom hfg ▷ A) ≫ (λ_ A).hom =
      (mg ≫ (eqToHom hg ▷ A') ≫ (λ_ A').hom) ≫ mf ≫ (eqToHom hf ▷ A) ≫ (λ_ A).hom := by
  subst hf hg hfg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hμ
  subst hμ
  have h : mg ≫ (𝟙_ 𝒞 ◁ mf) = mfg ≫ ((λ_ (𝟙_ 𝒞)).inv ▷ A) ≫ (α_ _ _ _).hom := by
    rw [reassoc_of% assoc]; simp
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.assoc]
  rw [← leftUnitor_naturality_assoc, reassoc_of% h]
  simp

lemma cone_key_id {A X : 𝒞} (m : A ⟶ X ⊗ A) (u : X ≅ 𝟙_ 𝒞) (hX : X = 𝟙_ 𝒞)
    (hu : u.hom = eqToHom hX) (hm : m = (λ_ A).inv ≫ (u.inv ▷ A)) :
    m ≫ (eqToHom hX ▷ A) ≫ (λ_ A).hom = 𝟙 A := by
  subst hm
  rw [← hu]
  simp

section Cone

variable {V : Type*} [Category V] (z : UPF V 𝒞) (S : W ⥤ V) {v₀ : V} (c : ∀ w, v₀ ⟶ S.obj w)
  (hc : ∀ {w w' : W} (f : w ⟶ w'), c w ≫ S.map f = c w') (h : z.precomp S = triv W 𝒞)

/-- The inverse of the comparison isomorphism of `coneFunctor`. -/
def coneIso {w w' : W} (f : w ⟶ w') : z.obj (c w') ≅ z.obj (c w) :=
  z.comp (c w) (S.map f) (c w') (hc f) ≪≫
    whiskerRightIso (eqToIso (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj f) h)) _ ≪≫ λ_ _

/-- Let `z` be a pseudofunctor on `V`, `S : W ⥤ V` a functor along which `z` restricts to the
trivial pseudofunctor, and `c` a cone over `S` with vertex `v₀`. Then `w ↦ z (c w)` is a functor
`W ⥤ Core 𝒞`: the compositors `z (c w') ≅ z (S f) ⊗ z (c w) = 𝟙 ⊗ z (c w) ≅ z (c w)` are
functorial by the unit and cocycle laws. -/
def coneFunctor : W ⥤ Core 𝒞 where
  obj w := ⟨z.obj (c w)⟩
  map f := ⟨(coneIso z S c hc h f).symm⟩
  map_id w := by
    apply Core.hom_ext
    change (coneIso z S c hc h (𝟙 w)).inv = 𝟙 _
    have h1 := z.comp_unit_right (c w) (S.map (𝟙 w)) (S.map_id w)
    have h2 := unit_hom_of_eq h (𝟙 w) rfl
    replace h2 : (z.unit (S.map (𝟙 w)) (S.map_id w)).hom =
        eqToHom (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj (𝟙 w)) h) := h2.trans (Category.comp_id _)
    have h3 : (coneIso z S c hc h (𝟙 w)).hom = 𝟙 _ :=
      cone_key_id (z.comp (c w) (S.map (𝟙 w)) (c w) (hc (𝟙 w))).hom
        (z.unit (S.map (𝟙 w)) (S.map_id w)) (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj (𝟙 w)) h) h2 h1
    rw [← cancel_epi (coneIso z S c hc h (𝟙 w)).hom, Iso.hom_inv_id, h3, Category.comp_id]
  map_comp {w w' w''} f g := by
    apply Core.hom_ext
    change (coneIso z S c hc h (f ≫ g)).inv =
      (coneIso z S c hc h f).inv ≫ (coneIso z S c hc h g).inv
    rw [← IsIso.inv_eq_inv]
    simp only [IsIso.Iso.inv_inv, IsIso.inv_comp]
    have key := cone_key (z.comp (c w) (S.map f) (c w') (hc f)).hom
      (z.comp (c w') (S.map g) (c w'') (hc g)).hom
      (z.comp (c w) (S.map (f ≫ g)) (c w'') (hc (f ≫ g))).hom
      (z.comp (S.map f) (S.map g) (S.map (f ≫ g)) (S.map_comp f g).symm).hom
      (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj f) h) (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj g) h)
      (congrArg (fun Ψ : UPF W 𝒞 => Ψ.obj (f ≫ g)) h)
      (comp_hom_of_eq h f g (f ≫ g) rfl)
      (z.assoc (c w) (S.map f) (S.map g) (c w') (S.map (f ≫ g)) (c w'') (hc f)
        (S.map_comp f g).symm (hc g) (hc (f ≫ g)))
    exact key

end Cone

/-! ### The cone pseudofunctor on `WithInitial (Core 𝒞)` -/

variable (𝒞) in
/-- Objects of the cone pseudofunctor. -/
def coneObj (a b : WithInitial (Core 𝒞)) (f : a ⟶ b) : 𝒞 :=
  match a, b, f with
  | .star, .of X, _ => X.of
  | .star, .star, _ => 𝟙_ 𝒞
  | .of _, .of _, _ => 𝟙_ 𝒞
  | .of _, .star, _ => 𝟙_ 𝒞

variable (𝒞) in
/-- Compositors of the cone pseudofunctor. -/
def coneComp (a b c : WithInitial (Core 𝒞)) (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c)
    (e : f ≫ g = h) : coneObj 𝒞 _ _ h ≅ coneObj 𝒞 _ _ g ⊗ coneObj 𝒞 _ _ f :=
  match a, b, c, f, g, h, e with
  | .star, .star, .star, _, _, _, _ => (λ_ _).symm
  | .star, .star, .of _, _, _, _, _ => (ρ_ _).symm
  | .star, .of _, .of _, _, g, _, _ => (WithInitial.down g).iso.symm ≪≫ (λ_ _).symm
  | .of _, .of _, .of _, _, _, _, _ => (λ_ _).symm
  | .of _, .star, _, f, _, _, _ => (f : PEmpty).elim
  | _, .of _, .star, _, g, _, _ => (g : PEmpty).elim

variable (𝒞) in
/-- Unitors of the cone pseudofunctor. -/
def coneUnit (a : WithInitial (Core 𝒞)) (f : a ⟶ a) (hf : f = 𝟙 a) : coneObj 𝒞 _ _ f ≅ 𝟙_ 𝒞 :=
  match a, f, hf with
  | .star, _, _ => Iso.refl _
  | .of _, _, _ => Iso.refl _

variable (𝒞) in
/-- The **cone pseudofunctor** on `WithInitial (Core 𝒞)`. -/
def coneUPF : UPF (WithInitial (Core 𝒞)) 𝒞 where
  obj {a b} := coneObj 𝒞 a b
  comp {a b c} := coneComp 𝒞 a b c
  unit {a} := coneUnit 𝒞 a
  comp_unit_left := by
    rintro (a | _) (b | _) f g hf
    · simp [coneComp, coneUnit, coneObj, unitors_inv_equal]
    · exact (g : PEmpty).elim
    · simp [coneComp, coneUnit, coneObj]
    · simp [coneComp, coneUnit, coneObj, unitors_inv_equal]
  comp_unit_right := by
    rintro (a | _) (b | _) f g hg
    · simp [coneComp, coneUnit, coneObj, unitors_inv_equal]
    · exact (f : PEmpty).elim
    · subst hg
      simp [coneComp, coneUnit, coneObj]
    · simp [coneComp, coneUnit, coneObj, unitors_inv_equal]
  assoc := by
    rintro (a | _) (b | _) (c | _) (d | _) f g k fg gk fgk h₁ h₂ h₃ h₄
    all_goals first
      | exact (f : PEmpty).elim
      | exact (g : PEmpty).elim
      | exact (k : PEmpty).elim
      | (subst h₁ h₂ h₃
         simp [coneComp, coneObj, unitors_inv_equal]
         try monoidal)

end UPF

/-! ### The left cone of a chain of composable arrows -/

section ConeFunctor

variable {C : Type*} [Category C] {n : ℕ}

/-- Objects of the left cone `b⁺` of a chain `b`. -/
def coneFunObj (b : Fin (n + 1) ⥤ C) (i : Fin (n + 2)) : WithInitial C :=
  Fin.cases .star (fun j => .of (b.obj j)) i

/-- Morphisms of the left cone `b⁺` of a chain `b`. -/
def coneFunMap (b : Fin (n + 1) ⥤ C) :
    ∀ i j : Fin (n + 2), i ≤ j → (coneFunObj b i ⟶ coneFunObj b j) :=
  Fin.cases (motive := fun i => ∀ j, i ≤ j → (coneFunObj b i ⟶ coneFunObj b j))
    (fun _ _ => WithInitial.starInitial.to _)
    (fun i => Fin.cases (motive := fun j => i.succ ≤ j → (coneFunObj b i.succ ⟶ coneFunObj b j))
      (fun h => absurd h (not_le.2 (Fin.succ_pos i)))
      (fun _ h => WithInitial.incl.map (b.map (homOfLE (Fin.succ_le_succ_iff.1 h)))))

/-- The **left cone** `b⁺ : [n + 1] ⥤ WithInitial C` of a chain `b : [n] ⥤ C`:
`0 ↦ star`, `j + 1 ↦ b j`. -/
def cone (b : Fin (n + 1) ⥤ C) : Fin (n + 2) ⥤ WithInitial C where
  obj := coneFunObj b
  map f := coneFunMap b _ _ (leOfHom f)
  map_id i := by
    induction i using Fin.cases with
    | zero => exact WithInitial.starInitial.hom_ext _ _
    | succ i => exact b.map_id i
  map_comp {i j k} f g := by
    induction i using Fin.cases with
    | zero => exact WithInitial.starInitial.hom_ext _ _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos i))
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd (leOfHom g) (not_le.2 (Fin.succ_pos j))
        | succ k =>
          exact b.map_comp (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom f)))
            (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom g)))

end ConeFunctor

/-- The left cone is natural for the décalage shift of `QuasiCore`. -/
lemma cone_whisker {C : Type*} [Category C] {a b : SimplexCategory} (f : a ⟶ b)
    (x : Fin (b.len + 1) ⥤ C) :
    cone ((SimplexCategory.toCat.map f).toFunctor ⋙ x) =
      (SimplexCategory.toCat.map (shiftHom f)).toFunctor ⋙ cone x := by
  refine Functor.hext (fun i => ?_) (fun i j φ => ?_)
  · induction i using Fin.cases <;> rfl
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact heq_of_eq (WithInitial.starInitial.hom_ext _ _)
      | succ j => exact heq_of_eq (WithInitial.starInitial.hom_ext _ _)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (leOfHom φ) (not_le.2 (Fin.succ_pos i))
      | succ j => exact HEq.rfl

/-- The `0`-th face of the left cone is the original chain. -/
lemma δ_zero_cone {C : Type*} [Category C] {n : ℕ} (x : Fin (n + 1) ⥤ C) :
    (SimplexCategory.toCat.map (SimplexCategory.δ (n := n) 0)).toFunctor ⋙ cone x =
      x ⋙ WithInitial.incl :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- The `0`-th vertex of the left cone is the cone point. -/
lemma const_zero_cone {C : Type*} [Category C] {n : ℕ} (x : Fin (n + 1) ⥤ C) :
    (SimplexCategory.toCat.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).toFunctor ⋙ cone x =
      (Functor.const _).obj .star :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (WithInitial.starInitial.hom_ext _ _))

variable (𝒞 : Type (u + 1)) [Category.{u} 𝒞] [MonoidalCategory 𝒞]

/-- The (unnormalised, Duskin-type) pseudofunctor nerve of `B(Core 𝒞, ⊗)`. -/
def _root_.NaturalCoherence.KleisliNerve : SSet.{u + 1} where
  obj Δ := UPF (Fin (Δ.unop.len + 1)) 𝒞
  map f := ↾fun Ψ => Ψ.precomp (SimplexCategory.toCat.map f.unop).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl


namespace UPF

variable {𝒞}

/-- A pseudofunctor `W → B(Core 𝒞, ⊗)` induces a simplicial map from the nerve of `W`. -/
def nerveMap {W : Type (u + 1)} [Category.{u} W] (Ψ : UPF W 𝒞) :
    nerve W ⟶ NaturalCoherence.KleisliNerve 𝒞 where
  app _ := ↾fun x => Ψ.precomp x
  naturality _ _ _ := rfl

end UPF

/-- The unique vertex-type base point: the trivial pseudofunctor on `[0]`. -/
def pt : (NaturalCoherence.KleisliNerve 𝒞) _⦋0⦌ := UPF.triv (Fin 1) 𝒞

/-- The inclusion of the nerve of `Core 𝒞` into the mapping space `Hom^L(pt, pt)`. -/
def inclCore : nerve (Core 𝒞) ⟶ LMap (NaturalCoherence.KleisliNerve 𝒞) (pt 𝒞) (pt 𝒞) where
  app Δ := ↾fun x => ⟨(UPF.coneUPF 𝒞).precomp (cone (n := Δ.unop.len) x), by
    constructor
    · exact (congrArg (UPF.coneUPF 𝒞).precomp (const_zero_cone x)).trans rfl
    · exact (congrArg (UPF.coneUPF 𝒞).precomp (δ_zero_cone x)).trans rfl⟩
  naturality Δ Δ' g := by
    ext x
    apply Subtype.ext
    exact congrArg (UPF.coneUPF 𝒞).precomp (cone_whisker g.unop x)

/-- The truncation of the mapping space `Hom^L(pt, pt)` to the nerve of `Core 𝒞`. -/
def truncCore : LMap (NaturalCoherence.KleisliNerve 𝒞) (pt 𝒞) (pt 𝒞) ⟶ nerve (Core 𝒞) where
  app Δ := ↾fun z => UPF.coneFunctor (W := Fin (Δ.unop.len + 1))
    (z.1 : UPF (Fin (Δ.unop.len + 1 + 1)) 𝒞)
    (SimplexCategory.toCat.map (SimplexCategory.δ (n := Δ.unop.len) 0)).toFunctor
    (v₀ := (0 : Fin (Δ.unop.len + 1 + 1))) (fun _ => homOfLE (Fin.zero_le _))
    (fun _ => Subsingleton.elim _ _) z.2.2
  naturality Δ Δ' g := by
    ext z
    rfl

lemma coneIso_cone {n : ℕ} (x : Fin (n + 1) ⥤ Core 𝒞)
    (hc : ∀ {w w' : Fin (n + 1)} (f : w ⟶ w'),
      (homOfLE (Fin.zero_le _) : (0 : Fin (n + 1 + 1)) ⟶ _) ≫
        (SimplexCategory.toCat.map (SimplexCategory.δ (n := n) 0)).toFunctor.map f =
          homOfLE (Fin.zero_le _))
    (h : ((UPF.coneUPF 𝒞).precomp (cone x)).precomp
      (SimplexCategory.toCat.map (SimplexCategory.δ (n := n) 0)).toFunctor = UPF.triv _ 𝒞)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    UPF.coneIso ((UPF.coneUPF 𝒞).precomp (cone x))
      (SimplexCategory.toCat.map (SimplexCategory.δ (n := n) 0)).toFunctor
      (v₀ := (0 : Fin (n + 1 + 1))) (fun _ => homOfLE (Fin.zero_le _)) hc h f =
        (x.map f).iso.symm := by
  ext
  change ((x.map f).iso.inv ≫ (λ_ (x.obj i).of).inv) ≫
    (eqToHom (rfl : 𝟙_ 𝒞 = 𝟙_ 𝒞) ▷ (x.obj i).of) ≫ (λ_ (x.obj i).of).hom = (x.map f).iso.inv
  simp

lemma inclCore_truncCore : inclCore 𝒞 ≫ truncCore 𝒞 = 𝟙 _ := by
  ext Δ x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  apply Core.hom_ext
  refine (congrArg (fun e : _ ≅ _ => e.symm.hom)
    (coneIso_cone 𝒞 (n := Δ.unop.len) x (fun _ => Subsingleton.elim _ _)
      ((congrArg (UPF.coneUPF 𝒞).precomp (δ_zero_cone x)).trans rfl) f)).trans ?_
  change (x.map f).iso.hom = (𝟙 _ ≫ x.map f ≫ 𝟙 _).iso.hom
  simp

/-- The functor induced on cores by a functor whose underlying functor is faithful. -/
instance core_faithful {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Faithful] :
    F.core.Faithful where
  map_injective {_ _} _ _ h := Core.hom_ext (F.map_injective (congrArg (fun k => k.iso.hom) h))

variable {𝒞}

/-- **The comparison, constructed.** For functors `D : Type u ⥤ 𝒞` ("discrete spaces") and
`G : 𝒞 ⥤ Type u` ("`π₀`", or "underlying set") with faithful composite, the pseudofunctor nerve
`KleisliNerve 𝒞` with its vertex `pt` satisfies the comparison "assumption"
`PresheafKleisli.KleisliDiscreteComparison`: this is a construction, not a hypothesis. -/
def kleisliDiscreteComparison (D : Type u ⥤ 𝒞) (G : 𝒞 ⥤ Type u) [(D ⋙ G).Faithful] :
    KleisliDiscreteComparison (NaturalCoherence.KleisliNerve 𝒞) (pt 𝒞) where
  incl := CategoryTheory.nerveMap D.core ≫ inclCore 𝒞
  trunc := truncCore 𝒞 ≫ CategoryTheory.nerveMap G.core
  F := (D ⋙ G).core
  faithful := inferInstance
  comp_eq := by
    rw [Category.assoc, reassoc_of% (inclCore_truncCore 𝒞)]
    rfl

/-- **The pseudofunctor nerve of `B(Core 𝒞, ⊗)` does not have empty-or-contractible mapping
spaces**, as soon as `𝒞` receives sets faithfully. -/
theorem not_emptyOrContractibleMaps_kleisliNerve (D : Type u ⥤ 𝒞) (G : 𝒞 ⥤ Type u)
    [(D ⋙ G).Faithful] : ¬ EmptyOrContractibleMaps (NaturalCoherence.KleisliNerve 𝒞) :=
  (kleisliDiscreteComparison D G).not_emptyOrContractibleMaps

/-- More precisely: the mapping space `Hom^L(pt, pt)` is not empty or contractible. -/
theorem lmap_pt_not_emptyOrContractible (D : Type u ⥤ 𝒞) (G : 𝒞 ⥤ Type u)
    [(D ⋙ G).Faithful] :
    ¬ EmptyOrContractible (LMap (NaturalCoherence.KleisliNerve 𝒞) (pt 𝒞) (pt 𝒞)) :=
  (kleisliDiscreteComparison D G).lmap_not_emptyOrContractible

end NaturalCoherence.KleisliNerve
