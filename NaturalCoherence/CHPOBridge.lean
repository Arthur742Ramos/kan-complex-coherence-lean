module

public import NaturalCoherence.CoreComponents
public import NaturalCoherence.LambdaFullRetract
public import NaturalCoherence.Recipes
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.Order.OmegaCompletePartialOrder

@[expose] public section


/-!
# The conditional CHPO bridge

Homotopy domain theory (Martínez-Rivillas–de Queiroz) works with *homotopy partial orders*
(h.p.o.: ∞-categories whose mapping spaces are each empty or contractible) and *complete* ones
(c.h.p.o.: with an initial object and colimits of ω-chains). This file gives order-level
definitions of these notions for simplicial sets and connects them to the theorems of
`QuasiCore`, `JoyalCore`, `CoreComponents`, `RealizedContraction`, `PosetCore` and
`LambdaFullRetract`. Every theorem is **conditional** on the hypotheses in its statement.

## Definitions (for `X : SSet.{u}`)

* `homLE X x y : Prop := Nonempty ((LMap X x y) _⦋0⦌)`: the left mapping space `Hom^L_X(x, y)`
  has a vertex; equivalently (`homLE_iff_nonempty_edge`, through `lmapZeroEquivEdge`) there is an
  edge `x → y`.
* `IsHPO X : Prop := X.Quasicategory ∧ EmptyOrContractibleMaps X`.
* `homLE_refl` (any `X`), `homLE_trans` (quasicategories, inner `2`-horn filling),
  `homPreorder` (the resulting `Preorder` on vertices; a `def`, not an instance).
* `IsOmegaChain X c` (`c : ℕ → X _⦋0⦌` with `homLE X (c n) (c (n + 1))`), `IsHomLUB X c s`
  (`s` is an upper bound of `c` below every upper bound, for `homLE`).
* `structure IsCHPO X : Prop`: `IsHPO X`, a `homLE`-least vertex, and a `homLE`-least upper bound
  for every ω-chain of vertices.
* `HomMonotone f`, `HomContinuous f` for vertex functions `f : X _⦋0⦌ → Y _⦋0⦌`
  (`homMonotone_app`: the vertex function of a simplicial map is monotone).

**The completeness clause is the order-level shadow of the ∞-categorical one.** Mathlib at this
pin cannot state colimits of ω-chains in a quasicategory, and none are stated here. In an h.p.o.
a colimit of an ω-chain is in particular a least upper bound of its vertices for `homLE`, and an
initial object is in particular `homLE`-least; so every c.h.p.o. in the ∞-categorical sense
satisfies `IsCHPO`, and every theorem below with hypothesis `IsCHPO` (or a weaker one) applies to
it. The converse is not claimed. Similarly `HomContinuous` is the order-level shadow of
preservation of those colimits.

## Bridges

* **A (Kan ⇒ symmetric).** `homLE_symm`, `homLE_equivalence`, `homLE_iff_π₀_eq`; comparison with
  the native path relation `Lambda.pathRel`: `pathRel_toNKan_iff` (for a `ChosenKan`),
  `pathRel_ofKanComplex_iff` (for a Mathlib Kan complex with classically chosen fillers). The two
  notions of Kan complex are related only through `ChosenKan.toNKan` (universe `0`), which is the
  form used here.
* **B (Kan with empty-or-contractible maps ⇒ homotopically discrete).** `core_eq_top_of_kan`,
  `kan_comp_isContractibleKan`, `kan_homotopyClasses_unique`,
  `kan_comp_realization_contractibleSpace`, `kan_pathComponent_contractibleSpace`,
  `kan_homotopicallyDiscrete`.
* **C (Kan h.p.o. with a least vertex ⇒ contractible).** `isContractibleKan_of_bot`,
  `contractibleSpace_of_bot`, `IsCHPO.isContractibleKan_of_kan`,
  `IsCHPO.contractibleSpace_of_kan`, `IsCHPO.homLE_of_kan`.
* **D (Kan + antisymmetric ⇒ discrete order).** `homLE_iff_eq_of_antisymm`,
  `subsingleton_of_antisymm_of_bot`, `unique_of_antisymm_of_bot`; maps to nerves of partial
  orders: `homLE_nerve_iff`, `app_eq_of_homLE_of_kan`, `app_eq_of_π₀_eq_of_kan`,
  `not_homLE_of_kan_of_lt` (a restatement of `PosetCore.not_kan_realizes_lt`).
* **E (λ-model collapse).** `reflexive_collapse_of_symm` (any `X` with symmetric, transitive
  `homLE`), `reflexive_kan_collapse`, `reflexive_kanHPO_contractible`,
  `IsCHPO.reflexive_kan_contractible`, native forms `native_reflexive_kan_collapse` (this is
  `Lambda.kan_pathRel_collapse`), `chosenKan_reflexive_collapse`; contrapositives
  `not_kanComplex_of_reflexive_nontrivial`, `exists_not_isInvEdge_of_reflexive_nontrivial`,
  `core_ne_top_of_reflexive_nontrivial`; and `sphere_not_isHPO`.

## Non-vacuity of the definitions

`nerve_isHPO`, `nerve_isCHPO`: the nerve of a preorder is an h.p.o., and the nerve of an
ω-complete partial order with a bottom element satisfies `IsCHPO` (with `homLE` the order,
`homLE_nerve_iff`). These are the classical, `1`-categorical examples; they are Kan complexes
only when the order is discrete (`eq_of_le_of_kanComplex_nerve`, `not_kanComplex_nerve_of_lt`).

## Not claimed

No ∞-categorical colimits, initial objects or continuous functors; no Scott topology; no
construction of a c.h.p.o. with nontrivial higher cells, of a reflexive object in c.h.p.o.'s, or
of `K∞`; no statement that a nontrivial Kan c.h.p.o. exists (Bridge C says there is none).
Bridge E is about `Lambda.OrderedAdmRetract` (abstraction defined on a class of functions
containing all `homLE`-monotone ones, evaluation monotone in both arguments); it says nothing
about retracts whose admissible class is smaller than the monotone maps (for instance only the
`HomContinuous` ones), unless every monotone map is admissible.
-/

open CategoryTheory Simplicial SSet Opposite Topology

universe u

namespace NaturalCoherence.CHPOBridge

open NaturalCoherence NaturalCoherence.Based NaturalCoherence.HomotopyDiagonal
open QuasiCore CoreComponents

/-! ### Definitions -/

section Defs

/-- The **hom-relation**: the left mapping space `Hom^L_X(x, y)` has a vertex. -/
def homLE (X : SSet.{u}) (x y : X _⦋0⦌) : Prop := Nonempty ((LMap X x y) _⦋0⦌)

/-- A **homotopy partial order** (h.p.o.): a quasicategory whose left mapping spaces are each
empty or a contractible Kan complex. -/
def IsHPO (X : SSet.{u}) : Prop := X.Quasicategory ∧ EmptyOrContractibleMaps X

/-- An ω-chain of vertices for the hom-relation. -/
def IsOmegaChain (X : SSet.{u}) (c : ℕ → X _⦋0⦌) : Prop := ∀ n, homLE X (c n) (c (n + 1))

/-- `s` is a least upper bound of the sequence `c` for the hom-relation. -/
def IsHomLUB (X : SSet.{u}) (c : ℕ → X _⦋0⦌) (s : X _⦋0⦌) : Prop :=
  (∀ n, homLE X (c n) s) ∧ ∀ t, (∀ n, homLE X (c n) t) → homLE X s t

/-- A **complete homotopy partial order**, at the level of the hom-relation: an h.p.o. with a
`homLE`-least vertex in which every ω-chain of vertices has a `homLE`-least upper bound.

This is the order-level shadow of the ∞-categorical definition (initial object and colimits of
ω-chains), which Mathlib cannot state at this pin. In an h.p.o. a colimit of an ω-chain is in
particular a `homLE`-least upper bound and an initial object is `homLE`-least, so every c.h.p.o.
in the ∞-categorical sense satisfies `IsCHPO`. -/
structure IsCHPO (X : SSet.{u}) : Prop where
  hpo : IsHPO X
  exists_bot : ∃ b : X _⦋0⦌, ∀ x, homLE X b x
  exists_lub : ∀ c : ℕ → X _⦋0⦌, IsOmegaChain X c → ∃ s, IsHomLUB X c s

/-- A vertex function monotone for the hom-relations. -/
def HomMonotone {X Y : SSet.{u}} (f : X _⦋0⦌ → Y _⦋0⦌) : Prop :=
  ∀ ⦃x y⦄, homLE X x y → homLE Y (f x) (f y)

/-- A vertex function that is monotone and preserves least upper bounds of ω-chains for the
hom-relations (the order-level shadow of preservation of colimits of ω-chains). -/
def HomContinuous {X Y : SSet.{u}} (f : X _⦋0⦌ → Y _⦋0⦌) : Prop :=
  HomMonotone f ∧ ∀ (c : ℕ → X _⦋0⦌) (s : X _⦋0⦌), IsOmegaChain X c → IsHomLUB X c s →
    IsHomLUB Y (fun n => f (c n)) (f s)

end Defs

/-! ### The hom-relation is a preorder on a quasicategory -/

section Preorder

variable {X Y : SSet.{u}}

/-- `homLE X x y` iff there is an edge `x → y`. -/
theorem homLE_iff_nonempty_edge {x y : X _⦋0⦌} : homLE X x y ↔ Nonempty (X.Edge x y) :=
  ⟨fun ⟨e⟩ => ⟨lmapZeroEquivEdge x y e⟩, fun ⟨e⟩ => ⟨(lmapZeroEquivEdge x y).symm e⟩⟩

/-- An edge witnesses the hom-relation between its endpoints. -/
theorem homLE_of_edge (e : X _⦋1⦌) : homLE X (X.δ 1 e) (X.δ 0 e) :=
  homLE_iff_nonempty_edge.2 ⟨Edge.mk' e⟩

/-- Reflexivity (degenerate edges); no hypothesis on `X`. -/
theorem homLE_refl (x : X _⦋0⦌) : homLE X x x := ⟨baseEdge x⟩

/-- Transitivity, by filling inner `2`-horns. -/
theorem homLE_trans [X.Quasicategory] {x y z : X _⦋0⦌} (h₁ : homLE X x y) (h₂ : homLE X y z) :
    homLE X x z := by
  rw [homLE_iff_nonempty_edge] at h₁ h₂ ⊢
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  obtain ⟨h, -⟩ := exists_compStruct_inner f g
  exact ⟨h⟩

/-- The hom-preorder on the vertices of a quasicategory (a definition, not an instance). -/
@[reducible] def homPreorder (X : SSet.{u}) [X.Quasicategory] : _root_.Preorder (X _⦋0⦌) where
  le := homLE X
  le_refl := homLE_refl
  le_trans _ _ _ := homLE_trans

theorem IsHPO.homLE_trans (h : IsHPO X) {x y z : X _⦋0⦌} (h₁ : homLE X x y) (h₂ : homLE X y z) :
    homLE X x z :=
  haveI := h.1
  CHPOBridge.homLE_trans h₁ h₂

/-- Simplicial maps are monotone on vertices. -/
theorem homLE_app (φ : X ⟶ Y) {x y : X _⦋0⦌} (h : homLE X x y) :
    homLE Y (φ.app _ x) (φ.app _ y) :=
  h.map ((lmapMap φ x y).app _)

theorem homMonotone_app (φ : X ⟶ Y) : HomMonotone (X := X) (Y := Y) (φ.app (op ⦋0⦌)) :=
  fun _ _ h => homLE_app φ h

theorem HomContinuous.monotone {f : X _⦋0⦌ → Y _⦋0⦌} (h : HomContinuous f) : HomMonotone f := h.1

/-- An ω-chain is monotone in the index (quasicategories). -/
theorem IsOmegaChain.le [X.Quasicategory] {c : ℕ → X _⦋0⦌} (hc : IsOmegaChain X c) {m n : ℕ}
    (hmn : m ≤ n) : homLE X (c m) (c n) := by
  induction hmn with
  | refl => exact homLE_refl _
  | step _ ih => exact homLE_trans ih (hc _)

/-- Least upper bounds are unique up to the symmetrized hom-relation. -/
theorem IsHomLUB.homLE {c : ℕ → X _⦋0⦌} {s t : X _⦋0⦌} (hs : IsHomLUB X c s)
    (ht : IsHomLUB X c t) : homLE X s t ∧ homLE X t s :=
  ⟨hs.2 t ht.1, ht.2 s hs.1⟩

end Preorder

/-! ### Bridge A: in a Kan complex the hom-relation is symmetric -/

section BridgeA

variable {X : SSet.{u}}

/-- **Bridge A.** In a Kan complex the hom-relation is equality in `π₀`. -/
theorem homLE_iff_π₀_eq [KanComplex X] (x y : X _⦋0⦌) : homLE X x y ↔ π₀.mk x = π₀.mk y :=
  (π₀_eq_iff_lmap_nonempty x y).symm

/-- **Bridge A.** In a Kan complex the hom-relation is symmetric. -/
theorem homLE_symm [KanComplex X] {x y : X _⦋0⦌} (h : homLE X x y) : homLE X y x :=
  (homLE_iff_π₀_eq y x).2 ((homLE_iff_π₀_eq x y).1 h).symm

/-- **Bridge A.** In a Kan complex the hom-relation is an equivalence relation. -/
theorem homLE_equivalence (X : SSet.{u}) [KanComplex X] : Equivalence (homLE X) :=
  ⟨homLE_refl, homLE_symm, homLE_trans⟩

/-- In a Kan complex every edge is reversible at the level of the hom-relation; the edge itself
is invertible (`CoreComponents.isInvEdge_of_kanComplex`). -/
theorem homLE_symm_iff [KanComplex X] (x y : X _⦋0⦌) : homLE X x y ↔ homLE X y x :=
  ⟨homLE_symm, homLE_symm⟩

/-- **Comparison with the native path relation.** For a chosen Kan complex `K`, the path relation
of the native Kan complex `K.toNKan` is the hom-relation of the simplicial set `K.X`. -/
theorem pathRel_toNKan_iff (K : ChosenKan.{0}) (a b : K.X _⦋0⦌) :
    Lambda.pathRel K.toNKan a b ↔ homLE K.X a b := by
  rw [homLE_iff_nonempty_edge]
  constructor
  · rintro ⟨p⟩
    exact ⟨Edge.mk p.simplex ((K.nface_eq (by omega) _).symm.trans p.source)
      ((K.nface_eq (by omega) _).symm.trans p.target)⟩
  · rintro ⟨e⟩
    exact ⟨{ simplex := e.edge
             source := (K.nface_eq (by omega) _).trans e.src_eq
             target := (K.nface_eq (by omega) _).trans e.tgt_eq }⟩

theorem pathRel_toNKan_eq (K : ChosenKan.{0}) :
    Lambda.pathRel K.toNKan = homLE K.X := by
  funext a b
  exact propext (pathRel_toNKan_iff K a b)

/-- The same for a Mathlib Kan complex with classically chosen fillers. -/
theorem pathRel_ofKanComplex_iff (X : SSet.{0}) [KanComplex X] (a b : X _⦋0⦌) :
    Lambda.pathRel (ChosenKan.ofKanComplex X).toNKan a b ↔ homLE X a b :=
  pathRel_toNKan_iff (ChosenKan.ofKanComplex X) a b

/-- The native path relation of a (chosen) Kan complex is equality in `π₀`. -/
theorem pathRel_toNKan_iff_π₀_eq (K : ChosenKan.{0}) (a b : K.X _⦋0⦌) :
    Lambda.pathRel K.toNKan a b ↔ π₀.mk a = π₀.mk b :=
  (pathRel_toNKan_iff K a b).trans (homLE_iff_π₀_eq a b)

end BridgeA

/-! ### Bridge B: a Kan complex with empty-or-contractible mapping spaces is homotopically
discrete -/

section BridgeB

variable {X : SSet.{u}}

/-- For a Kan complex the core is everything. -/
theorem core_eq_top_of_kan [KanComplex X] : core X = ⊤ := by
  refine top_unique ?_
  intro m s _ g
  exact isInvEdge_of_kanComplex _

/-- **Bridge B.** Every component of a Kan complex with empty or contractible mapping spaces is
a contractible Kan complex. -/
theorem kan_comp_isContractibleKan [KanComplex X] (h : EmptyOrContractibleMaps X) (x : X _⦋0⦌) :
    IsContractibleKan (Comp x) :=
  isContractibleKan_comp h x

/-- **Bridge B.** All pointed homotopy class sets in positive degree are singletons. (The Kan
hypothesis is not needed for this part: `QuasiCore.homotopyClasses_subsingleton`.) -/
theorem kan_homotopyClasses_unique (h : EmptyOrContractibleMaps X) (x : X _⦋0⦌) (n : ℕ) :
    Nonempty (Unique (HomotopyClasses X (n + 1) x)) :=
  haveI := homotopyClasses_subsingleton h x n
  ⟨{ default := HomotopyClasses.one, uniq := fun _ => Subsingleton.elim _ _ }⟩

/-- **Bridge B, realized.** The realization of every component is a contractible space. -/
theorem kan_comp_realization_contractibleSpace [KanComplex X] (h : EmptyOrContractibleMaps X)
    (x : X _⦋0⦌) : ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  RealizedContraction.contractibleSpace_toTop_of_isContractibleKan (isContractibleKan_comp h x)

/-- **Bridge B, realized.** Every path component of `|X|` is contractible. -/
theorem kan_pathComponent_contractibleSpace [KanComplex X] (h : EmptyOrContractibleMaps X)
    (p : SSet.toTop.obj X) : ContractibleSpace (pathComponent p) := by
  obtain ⟨v, q, rfl, -⟩ := exists_pathComponent_eq p
  have := kan_comp_realization_contractibleSpace h v
  exact (compHomeoPathComponent v q).symm.contractibleSpace

/-- **Bridge B, assembled.** A Kan h.p.o. is homotopically discrete. -/
theorem kan_homotopicallyDiscrete [KanComplex X] (h : EmptyOrContractibleMaps X) :
    core X = ⊤ ∧ (∀ x : X _⦋0⦌, IsContractibleKan (Comp x)) ∧
      (∀ (x : X _⦋0⦌) (n : ℕ), Nonempty (Unique (HomotopyClasses X (n + 1) x))) ∧
      ∀ p : SSet.toTop.obj X, ContractibleSpace (pathComponent p) :=
  ⟨core_eq_top_of_kan, kan_comp_isContractibleKan h, kan_homotopyClasses_unique h,
    kan_pathComponent_contractibleSpace h⟩

end BridgeB

/-! ### Bridge C: a Kan h.p.o. with a least vertex is contractible -/

section BridgeC

variable {X : SSet.{u}}

/-- With a `homLE`-least vertex, a Kan complex is connected for the hom-relation. -/
theorem homLE_of_bot [KanComplex X] (b : X _⦋0⦌) (hb : ∀ x, homLE X b x) (x y : X _⦋0⦌) :
    homLE X x y :=
  homLE_trans (homLE_symm (hb x)) (hb y)

/-- All vertices lie in one component. -/
theorem π₀_subsingleton_of_bot [KanComplex X] (b : X _⦋0⦌) (hb : ∀ x, homLE X b x) :
    Subsingleton (π₀ X) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective p
  obtain ⟨y, rfl⟩ := π₀.mk_surjective q
  exact (homLE_iff_π₀_eq x y).1 (homLE_of_bot b hb x y)

/-- **Bridge C.** A Kan complex with empty or contractible mapping spaces and a `homLE`-least
vertex is a contractible Kan complex. -/
theorem isContractibleKan_of_bot [KanComplex X] (h : EmptyOrContractibleMaps X) (b : X _⦋0⦌)
    (hb : ∀ x, homLE X b x) : IsContractibleKan X :=
  isContractibleKan_of_connected h b (homLE_of_bot b hb)

/-- **Bridge C, realized.** Then `|X|` is a contractible space. -/
theorem contractibleSpace_of_bot [KanComplex X] (h : EmptyOrContractibleMaps X) (b : X _⦋0⦌)
    (hb : ∀ x, homLE X b x) : ContractibleSpace (SSet.toTop.obj X) :=
  RealizedContraction.contractibleSpace_toTop_of_isContractibleKan (isContractibleKan_of_bot h b hb)

/-- **A Kan complex that is a CHPO is contractible** (only the h.p.o. condition and the least
vertex are used; ω-completeness plays no role). -/
theorem IsCHPO.isContractibleKan_of_kan [KanComplex X] (h : IsCHPO X) : IsContractibleKan X := by
  obtain ⟨b, hb⟩ := h.exists_bot
  exact isContractibleKan_of_bot h.hpo.2 b hb

theorem IsCHPO.contractibleSpace_of_kan [KanComplex X] (h : IsCHPO X) :
    ContractibleSpace (SSet.toTop.obj X) :=
  RealizedContraction.contractibleSpace_toTop_of_isContractibleKan h.isContractibleKan_of_kan

/-- In a Kan CHPO the hom-relation is the total relation: the order carries no information. -/
theorem IsCHPO.homLE_of_kan [KanComplex X] (h : IsCHPO X) (x y : X _⦋0⦌) : homLE X x y := by
  obtain ⟨b, hb⟩ := h.exists_bot
  exact homLE_of_bot b hb x y

end BridgeC

/-! ### Bridge D: antisymmetry in a Kan complex -/

section BridgeD

variable {X : SSet.{u}}

/-- **Bridge D.** If the hom-relation of a Kan complex is antisymmetric it is equality: distinct
vertices are never joined by an edge. -/
theorem homLE_iff_eq_of_antisymm [KanComplex X]
    (hanti : ∀ x y : X _⦋0⦌, homLE X x y → homLE X y x → x = y) (x y : X _⦋0⦌) :
    homLE X x y ↔ x = y :=
  ⟨fun h => hanti x y h (homLE_symm h), fun h => h ▸ homLE_refl x⟩

theorem homLE_eq_eq_of_antisymm [KanComplex X]
    (hanti : ∀ x y : X _⦋0⦌, homLE X x y → homLE X y x → x = y) : homLE X = Eq := by
  funext x y
  exact propext (homLE_iff_eq_of_antisymm hanti x y)

/-- Then every edge is a loop. -/
theorem δ_eq_of_antisymm [KanComplex X]
    (hanti : ∀ x y : X _⦋0⦌, homLE X x y → homLE X y x → x = y) (e : X _⦋1⦌) :
    X.δ 1 e = X.δ 0 e :=
  (homLE_iff_eq_of_antisymm hanti _ _).1 (homLE_of_edge e)

/-- **Bridge D.** With a `homLE`-least vertex there is only one vertex. -/
theorem subsingleton_of_antisymm_of_bot [KanComplex X]
    (hanti : ∀ x y : X _⦋0⦌, homLE X x y → homLE X y x → x = y) (b : X _⦋0⦌)
    (hb : ∀ x, homLE X b x) : Subsingleton (X _⦋0⦌) :=
  ⟨fun x y => (homLE_iff_eq_of_antisymm hanti x y).1 (homLE_of_bot b hb x y)⟩

theorem unique_of_antisymm_of_bot [KanComplex X]
    (hanti : ∀ x y : X _⦋0⦌, homLE X x y → homLE X y x → x = y) (b : X _⦋0⦌)
    (hb : ∀ x, homLE X b x) : Nonempty (Unique (X _⦋0⦌)) :=
  haveI := subsingleton_of_antisymm_of_bot hanti b hb
  ⟨{ default := b, uniq := fun _ => Subsingleton.elim _ _ }⟩

/-! #### Nerves of (pre)orders -/

open PosetCore

/-- In the nerve of a preorder the hom-relation is the order. -/
theorem homLE_nerve_iff {P : Type u} [_root_.Preorder P] (x y : (nerve P) _⦋0⦌) :
    homLE (nerve P) x y ↔ x.obj 0 ≤ y.obj 0 := by
  rw [homLE_iff_nonempty_edge]
  constructor
  · rintro ⟨e⟩
    have h1 : (e.edge.obj 0 : P) = x.obj 0 :=
      (nerve_δ_obj e.edge 1 0).symm.trans
        (congrArg (fun s : (nerve P) _⦋0⦌ => s.obj 0) e.src_eq)
    have h0 : (e.edge.obj 1 : P) = y.obj 0 :=
      (nerve_δ_obj e.edge 0 0).symm.trans
        (congrArg (fun s : (nerve P) _⦋0⦌ => s.obj 0) e.tgt_eq)
    rw [← h1, ← h0]
    exact nerve_mono e.edge (by decide)
  · intro h
    let s : (nerve P) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE h)
    refine ⟨Edge.mk s (nerve_ext fun k => ?_) (nerve_ext fun k => ?_)⟩
    · refine (nerve_δ_obj s 1 k).trans ?_
      change Fin 1 at k
      rw [Fin.fin_one_eq_zero k]
      rfl
    · refine (nerve_δ_obj s 0 k).trans ?_
      change Fin 1 at k
      rw [Fin.fin_one_eq_zero k]
      rfl

/-- A simplicial map from a Kan complex to the nerve of a partial order identifies
`homLE`-related vertices. -/
theorem app_eq_of_homLE_of_kan {P : Type u} [PartialOrder P] {K : SSet.{u}} [KanComplex K]
    (g : K ⟶ nerve P) {x y : K _⦋0⦌} (h : homLE K x y) :
    (g.app _ x).obj 0 = (g.app _ y).obj 0 :=
  le_antisymm ((homLE_nerve_iff _ _).1 (homLE_app g h))
    ((homLE_nerve_iff _ _).1 (homLE_app g (homLE_symm h)))

/-- **A simplicial map from a Kan complex to the nerve of a partial order is constant on
components.** -/
theorem app_eq_of_π₀_eq_of_kan {P : Type u} [PartialOrder P] {K : SSet.{u}} [KanComplex K]
    (g : K ⟶ nerve P) {x y : K _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    (g.app _ x).obj 0 = (g.app _ y).obj 0 :=
  app_eq_of_homLE_of_kan g ((homLE_iff_π₀_eq x y).2 h)

/-- `PosetCore.not_kan_realizes_lt` in the language of the hom-relation: vertices of a Kan
complex whose images are strictly ordered are not `homLE`-related. -/
theorem not_homLE_of_kan_of_lt {P : Type u} [PartialOrder P] {K : SSet.{u}} [KanComplex K]
    (g : K ⟶ nerve P) {x y : K _⦋0⦌} (hlt : (g.app _ x).obj 0 < (g.app _ y).obj 0) :
    ¬ homLE K x y :=
  fun h => hlt.ne (app_eq_of_homLE_of_kan g h)

end BridgeD

/-! ### Bridge E: reflexive objects (λ-models) -/

section BridgeE

open Lambda

variable {X : SSet.{u}}

/-- The order obstruction for the hom-relation: an `OrderedAdmRetract` on the vertices of `X`
whose order is `homLE X` has at most one vertex as soon as `homLE X` is symmetric and
transitive. -/
theorem reflexive_collapse_of_symm (R : OrderedAdmRetract (X _⦋0⦌)) (hle : R.le = homLE X)
    (hsymm : ∀ {x y : X _⦋0⦌}, homLE X x y → homLE X y x)
    (htrans : ∀ {x y z : X _⦋0⦌}, homLE X x y → homLE X y z → homLE X x z) :
    Subsingleton (X _⦋0⦌) :=
  R.subsingleton_of_symmetric (fun a => hle ▸ homLE_refl a)
    (fun h => hle ▸ hsymm (hle ▸ h)) (fun h₁ h₂ => hle ▸ htrans (hle ▸ h₁) (hle ▸ h₂))

/-- **Bridge E.** A reflexive object on a Kan complex, with all `homLE`-monotone maps admissible
and monotone evaluation, has at most one vertex. -/
theorem reflexive_kan_collapse [KanComplex X] (R : OrderedAdmRetract (X _⦋0⦌))
    (hle : R.le = homLE X) : Subsingleton (X _⦋0⦌) :=
  reflexive_collapse_of_symm R hle homLE_symm homLE_trans

/-- The carrier of an `OrderedAdmRetract` has a point: the abstraction of the identity. -/
def reflexivePoint {T : Type u} (R : OrderedAdmRetract T) : T :=
  R.ab id (R.adm_of_mono id fun h => h)

/-- **Bridge E + C.** A reflexive object on a Kan complex with empty or contractible mapping
spaces: one vertex, contractible Kan complex, contractible realization. -/
theorem reflexive_kanHPO_contractible [KanComplex X] (h : EmptyOrContractibleMaps X)
    (R : OrderedAdmRetract (X _⦋0⦌)) (hle : R.le = homLE X) :
    Nonempty (Unique (X _⦋0⦌)) ∧ IsContractibleKan X ∧
      ContractibleSpace (SSet.toTop.obj X) := by
  have := reflexive_kan_collapse R hle
  have hb : ∀ x, homLE X (reflexivePoint R) x := fun x =>
    Subsingleton.elim (reflexivePoint R) x ▸ homLE_refl _
  exact ⟨⟨{ default := reflexivePoint R, uniq := fun _ => Subsingleton.elim _ _ }⟩,
    isContractibleKan_of_bot h _ hb, contractibleSpace_of_bot h _ hb⟩

/-- **A reflexive Kan c.h.p.o. (monotone maps admissible) is trivial.** -/
theorem IsCHPO.reflexive_kan_contractible [KanComplex X] (h : IsCHPO X)
    (R : OrderedAdmRetract (X _⦋0⦌)) (hle : R.le = homLE X) :
    Nonempty (Unique (X _⦋0⦌)) ∧ IsContractibleKan X ∧
      ContractibleSpace (SSet.toTop.obj X) :=
  reflexive_kanHPO_contractible h.hpo.2 R hle

/-- **Bridge E, native form** (`Lambda.kan_pathRel_collapse`): a reflexive object on a native Kan
complex ordered by paths has at most one object. -/
theorem native_reflexive_kan_collapse (K : NKan) (R : OrderedAdmRetract K.Obj)
    (hle : R.le = pathRel K) : Subsingleton K.Obj :=
  kan_pathRel_collapse K R hle

/-- The native form for a chosen Kan complex, with the order stated as the hom-relation. -/
theorem chosenKan_reflexive_collapse (K : ChosenKan.{0}) (R : OrderedAdmRetract (K.X _⦋0⦌))
    (hle : R.le = homLE K.X) : Subsingleton (K.X _⦋0⦌) :=
  kan_pathRel_collapse K.toNKan R (hle.trans (pathRel_toNKan_eq K).symm)

/-! #### Contrapositive forms -/

/-- **A non-degenerate reflexive model ordered by its hom-relation is not a Kan complex.** -/
theorem not_kanComplex_of_reflexive_nontrivial (R : OrderedAdmRetract (X _⦋0⦌))
    (hle : R.le = homLE X) (hnt : ¬ Subsingleton (X _⦋0⦌)) : ¬ KanComplex X :=
  fun _ => hnt (reflexive_kan_collapse R hle)

/-- An invertible edge can be reversed. -/
theorem homLE_symm_of_isInvEdge {x y : X _⦋0⦌}
    (hinv : ∀ e : X _⦋1⦌, IsInvEdge e) (h : homLE X x y) : homLE X y x := by
  rw [homLE_iff_nonempty_edge] at h ⊢
  obtain ⟨e⟩ := h
  obtain ⟨I⟩ := hinv e.edge
  obtain ⟨e, rfl, rfl⟩ := e
  exact ⟨I.inv⟩

/-- **A non-degenerate reflexive model on a quasicategory has a non-invertible edge.** -/
theorem exists_not_isInvEdge_of_reflexive_nontrivial [X.Quasicategory]
    (R : OrderedAdmRetract (X _⦋0⦌)) (hle : R.le = homLE X) (hnt : ¬ Subsingleton (X _⦋0⦌)) :
    ∃ e : X _⦋1⦌, ¬ IsInvEdge e := by
  by_contra hcon
  have hinv : ∀ e : X _⦋1⦌, IsInvEdge e := fun e => not_not.1 fun he => hcon ⟨e, he⟩
  exact hnt (reflexive_collapse_of_symm R hle (homLE_symm_of_isInvEdge hinv) homLE_trans)

/-- **Its core is a proper subcomplex.** -/
theorem core_ne_top_of_reflexive_nontrivial [X.Quasicategory]
    (R : OrderedAdmRetract (X _⦋0⦌)) (hle : R.le = homLE X) (hnt : ¬ Subsingleton (X _⦋0⦌)) :
    core X ≠ ⊤ := by
  intro htop
  obtain ⟨e, he⟩ := exists_not_isInvEdge_of_reflexive_nontrivial R hle hnt
  have hmem : e ∈ (core X).obj (op ⦋1⦌) := by rw [htop]; trivial
  have := (mem_core_iff e).1 hmem (𝟙 _)
  rw [op_id, X.map_id] at this
  exact he this

/-- The Kan complexes `Sing Sⁿ⁺¹` are not h.p.o.'s. -/
theorem sphere_not_isHPO (n : ℕ) : ¬ IsHPO (TopCat.toSSet.obj (ActualSpheres.SphT n)) :=
  fun h => sphere_not_emptyOrContractibleMaps n h.2

end BridgeE

/-! ### Non-vacuity: nerves of ω-complete partial orders -/

section Nerve

/-- The nerve of a preorder is an h.p.o. -/
theorem nerve_isHPO (P : Type u) [_root_.Preorder P] : IsHPO (nerve P) :=
  ⟨inferInstance, nerve_emptyOrContractibleMaps P⟩

/-- The vertex of the nerve at an element. -/
def nerveVertex {P : Type u} [_root_.Preorder P] (a : P) : (nerve P) _⦋0⦌ :=
  ComposableArrows.mk₀ a

@[simp] lemma nerveVertex_obj {P : Type u} [_root_.Preorder P] (a : P) :
    (nerveVertex a).obj 0 = a := rfl

/-- **The nerve of an ω-complete partial order with a bottom element satisfies `IsCHPO`.** -/
theorem nerve_isCHPO (P : Type u) [OmegaCompletePartialOrder P] [OrderBot P] :
    IsCHPO (nerve P) where
  hpo := nerve_isHPO P
  exists_bot := ⟨nerveVertex ⊥, fun x => (homLE_nerve_iff _ _).2 bot_le⟩
  exists_lub c hc := by
    let ch : OmegaCompletePartialOrder.Chain P :=
      ⟨fun n => (c n).obj 0, monotone_nat_of_le_succ fun n => (homLE_nerve_iff _ _).1 (hc n)⟩
    refine ⟨nerveVertex (OmegaCompletePartialOrder.ωSup ch), fun n => ?_, fun t ht => ?_⟩
    · exact (homLE_nerve_iff _ _).2 (OmegaCompletePartialOrder.le_ωSup ch n)
    · exact (homLE_nerve_iff _ _).2
        (OmegaCompletePartialOrder.ωSup_le ch _ fun n => (homLE_nerve_iff _ _).1 (ht n))

/-- **The nerve of a partial order is a Kan complex only if the order is discrete.** In
particular the nerve of an ω-complete partial order with bottom and at least two elements is an
`IsCHPO` that is not a Kan complex. -/
theorem eq_of_le_of_kanComplex_nerve {P : Type u} [PartialOrder P] [KanComplex (nerve P)]
    {a b : P} (h : a ≤ b) : a = b :=
  le_antisymm h ((homLE_nerve_iff (nerveVertex b) (nerveVertex a)).1
    (homLE_symm ((homLE_nerve_iff (nerveVertex a) (nerveVertex b)).2 h)))

theorem not_kanComplex_nerve_of_lt {P : Type u} [PartialOrder P] {a b : P} (h : a < b) :
    ¬ KanComplex (nerve P) :=
  fun _ => h.ne (eq_of_le_of_kanComplex_nerve h.le)

end Nerve

/-! ### Continuous admissibility (the c.h.p.o. form of Bridge E)

In homotopy domain theory the admissible maps of a reflexive c.h.p.o. are the *continuous* ones,
not all monotone ones. On a Kan complex this makes no difference: the hom-relation is an
equivalence relation, so every monotone vertex function preserves least upper bounds of
ω-chains. -/

section Continuous

open Lambda

variable {X : SSet.{u}}

/-- On a Kan complex, every `homLE`-monotone vertex function is `HomContinuous`. -/
theorem homContinuous_of_monotone_of_kan [KanComplex X] {Y : SSet.{u}} [Y.Quasicategory]
    (f : X _⦋0⦌ → Y _⦋0⦌) (hf : HomMonotone f) : HomContinuous f := by
  refine ⟨hf, fun c s _ hs => ⟨fun n => hf (hs.1 n), fun t ht => ?_⟩⟩
  exact homLE_trans (hf (homLE_symm (hs.1 0))) (ht 0)

/-- **Bridge E, continuous form.** A reflexive object on a Kan complex in which every
`HomContinuous` self-map is admissible and evaluation is monotone (the reflexive c.h.p.o.
interface) has at most one vertex. -/
theorem reflexive_kan_collapse_continuous [KanComplex X] (R : AdmRetract (X _⦋0⦌))
    (ev_mono : ∀ {a a' b b' : X _⦋0⦌}, homLE X a a' → homLE X b b' →
      homLE X (R.ev a b) (R.ev a' b'))
    (adm_of_continuous : ∀ f : X _⦋0⦌ → X _⦋0⦌, HomContinuous f → R.Adm f) :
    Subsingleton (X _⦋0⦌) :=
  reflexive_kan_collapse
    { R with
      le := homLE X
      ev_mono := ev_mono
      adm_of_mono := fun f hf =>
        adm_of_continuous f (homContinuous_of_monotone_of_kan f fun _ _ h => hf h) } rfl

end Continuous

end NaturalCoherence.CHPOBridge
