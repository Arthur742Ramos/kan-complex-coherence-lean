module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open CategoryTheory Limits Simplicial SSet Opposite MonoidalClosed
universe u
namespace Paper

/-- R07. Ordinary means natural under every map of Kan complexes. -/
def Extends (A B : SSet.{u}) (i : A ⟶ B) : Prop :=
  ∃ w : ∀ (X : SSet.{u}) [KanComplex X], (A ⟶ X) → (B ⟶ X),
    (∀ (X Y : SSet.{u}) [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : A ⟶ X),
      w Y (x ≫ f) = w X x ≫ f) ∧
    ∀ (X : SSet.{u}) [KanComplex X] (x : A ⟶ X), i ≫ w X x = x

section
/-- Left cone on a map of `SimplexCategory`: `0 ↦ 0`, `i + 1 ↦ f i + 1`. -/
def shiftHom {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => Fin.cases 0 (fun j => (f.toOrderHom j).succ) i, by
      intro i j hij
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (not_le.mpr (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij))⟩

@[simp] lemma shiftHom_zero {a b : SimplexCategory} (f : a ⟶ b) :
    (shiftHom f).toOrderHom 0 = 0 := rfl

@[simp] lemma shiftHom_succ {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1)) :
    (shiftHom f).toOrderHom j.succ = (f.toOrderHom j).succ := rfl

/-- The left-cone functor `[n] ↦ [n + 1]`. -/
def shiftFunctor : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f := shiftHom f
  map_id a := by
    ext i; induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext i; induction i using Fin.cases <;> rfl

lemma shiftHom_id (a : SimplexCategory) : shiftHom (𝟙 a) = 𝟙 _ := shiftFunctor.map_id a

lemma shiftHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    shiftHom (f ≫ g) = shiftHom f ≫ shiftHom g := shiftFunctor.map_comp f g

/-- The décalage: `(Dec X)_n = X_{n+1}`. -/
def Dec (X : SSet.{u}) : SSet.{u} where
  obj m := X.obj (op ⦋m.unop.len + 1⦌)
  map g := X.map (shiftHom g.unop).op
  map_id m := by
    change X.map (shiftHom (𝟙 m.unop)).op = _
    rw [shiftHom_id]; exact X.map_id _
  map_comp f g := by
    change X.map (shiftHom (g.unop ≫ f.unop)).op = _
    rw [shiftHom_comp, op_comp, X.map_comp]

lemma const_shift {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ 0 ≫ shiftHom f = SimplexCategory.const ⦋0⦌ _ 0 := by
  ext i; fin_cases i; rfl

lemma δ_shift {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.δ (n := a.len) 0 ≫ shiftHom f = f ≫ SimplexCategory.δ 0 := by
  ext i; rfl

lemma mapmap (X : SSet.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (z : X.obj (op c)) :
    X.map f.op (X.map g.op z) = X.map (f ≫ g).op z := by
  rw [op_comp, Functor.map_comp_apply]

lemma lmap_mem_aux (X : SSet.{u}) (x y : X _⦋0⦌) {a b : SimplexCategory} (f : a ⟶ b)
    (z : X.obj (op ⦋b.len + 1⦌))
    (h0 : X.map (SimplexCategory.const ⦋0⦌ ⦋b.len + 1⦌ 0).op z = x)
    (h1 : X.map (SimplexCategory.δ (n := b.len) 0).op z = X.map (SimplexCategory.const b ⦋0⦌ 0).op y) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ 0).op (X.map (shiftHom f).op z) = x ∧
      X.map (SimplexCategory.δ (n := a.len) 0).op (X.map (shiftHom f).op z) =
        X.map (SimplexCategory.const a ⦋0⦌ 0).op y := by
  constructor
  · rw [mapmap, const_shift, h0]
  · rw [mapmap, δ_shift, ← mapmap, h1, mapmap]
    rfl

/-- The left mapping space `Hom^L_X(x, y)`: `n`-simplices are `(n+1)`-simplices of `X` with
vertex `0` at `x` and `0`-th face the constant `n`-simplex at `y`. -/
def LMapSub (X : SSet.{u}) (x y : X _⦋0⦌) : (Dec X).Subcomplex where
  obj m := {z | X.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ 0).op (z : X _⦋m.unop.len + 1⦌) = x ∧
      X.map (SimplexCategory.δ (n := m.unop.len) 0).op (z : X _⦋m.unop.len + 1⦌) =
        X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op y}
  map {_ _} g z hz := lmap_mem_aux X x y g.unop z hz.1 hz.2

/-- The left mapping space as a simplicial set. -/
abbrev LMap (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} := (LMapSub X x y).toSSet

end

section

variable {X : SSet.{u}}

/-- An edge is *invertible* if it has an inverse up to `2`-simplices (Mathlib's `InvStruct`). -/
def IsInvEdge (e : X _⦋1⦌) : Prop := Nonempty (Edge.InvStruct (Edge.mk' e))
variable (X) in
def core : X.Subcomplex where
  obj m := {s | ∀ g : ⦋1⦌ ⟶ m.unop, IsInvEdge (X.map g.op s)}
  map {m m'} f s hs g := by
    have := hs (g ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at this
end

/-- R40. Contractibility here includes fibrancy, via lifting against all monos. -/
def Ordered (X : SSet.{u}) : Prop :=
  X.Quasicategory ∧ ∀ x y : X _⦋0⦌,
    IsEmpty ((LMap X x y) _⦋0⦌) ∨
      (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (LMap X x y))

open MonoidalCategory CartesianMonoidalCategory
open scoped Topology Topology.Homotopy

/-- Ordinary horns, including the two horns in dimension one. -/
structure Choice where
  X : SSet.{u}
  fill : ∀ {n : ℕ} {i : Fin (n+2)}, ((Λ[n+1,i] : SSet.{u}) ⟶ X) → (Δ[n+1] ⟶ X)
  spec : ∀ {n : ℕ} {i : Fin (n+2)} (h : (Λ[n+1,i] : SSet.{u}) ⟶ X),
    Λ[n+1,i].ι ≫ fill h = h

def Strict (K L : Choice.{u}) (f : K.X ⟶ L.X) : Prop :=
  ∀ {n : ℕ} {i : Fin (n+2)} (h : (Λ[n+1,i] : SSet.{u}) ⟶ K.X),
    K.fill h ≫ f = L.fill (h ≫ f)

def WeakPoint (A : SSet.{u}) : Prop :=
  ∀ Z : SSet.{u}, ∀ [KanComplex Z],
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from A)).app Z))

abbrev Fiber {X : SSet.{u}} {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ X) : SSet.{u} :=
  pullback ((MonoidalClosed.pre ∂Δ[n].ι).app X)
    (curry (fst _ _ ≫ b) : ⊤_ SSet.{u} ⟶ (ihom (∂Δ[n] : SSet.{u})).obj X)

def AllExtend (X : SSet.{u}) (n : ℕ) : Prop :=
  ∀ b : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ g : Δ[n] ⟶ X, ∂Δ[n].ι ≫ g = b

/-- A parameter simplex of operations, natural for strict maps. -/
structure Operation (A S : SSet.{u}) where
  act : ∀ K : Choice.{u}, (A ⟶ K.X) → (S ⟶ K.X)
  nat : ∀ (K L : Choice.{u}) (f : K.X ⟶ L.X), Strict K L f →
    ∀ x : A ⟶ K.X, act L (x ≫ f) = act K x ≫ f

/-- Evaluate at the free choice with the universal input. -/
def Represents (A : SSet.{u}) (F : Choice.{u}) (j : A ⟶ F.X) : Prop :=
  ∀ S : SSet.{u}, Function.Bijective (fun w : Operation A S => w.act F j)

def Universal (A : SSet.{u}) (F : Choice.{u}) (j : A ⟶ F.X) : Prop :=
  Mono j ∧ SSet.anodyneExtensions j ∧
  ∀ (K : Choice.{u}) (x : A ⟶ K.X), ∃! f : F.X ⟶ K.X, Strict F K f ∧ j ≫ f = x

/-- The constant boundary condition for each strict extension of an input. -/
def Family {A : SSet.{u}} (F : Choice.{u}) (j : A ⟶ F.X) {n : ℕ}
    (b : (∂Δ[n] : SSet.{u}) ⟶ F.X) (m : ℕ) :=
  {w : Operation A (Δ[n] ⊗ Δ[m]) // ∀ (K : Choice.{u}) (f : F.X ⟶ K.X),
    Strict F K f → (∂Δ[n].ι ▷ Δ[m]) ≫ w.act K (j ≫ f) = fst _ _ ≫ b ≫ f}

def Parametric {A : SSet.{u}} (F : Choice.{u}) (j : A ⟶ F.X) : Prop :=
  ∀ n (b : (∂Δ[n] : SSet.{u}) ⟶ F.X),
    ∃ e : ∀ m, (Δ[m] ⟶ Fiber b) ≃ Family F j b m,
      (∀ m g, (e m g).val.act F j = uncurry (g ≫ pullback.fst ((MonoidalClosed.pre ∂Δ[n].ι).app F.X) (curry (fst _ _ ≫ b) : ⊤_ SSet.{u} ⟶ (ihom (∂Δ[n] : SSet.{u})).obj F.X))) ∧
      ∀ m k (θ : Δ[k] ⟶ Δ[m]) (g : Δ[m] ⟶ Fiber b) (K : Choice.{u}) (x : A ⟶ K.X),
        (e k (θ ≫ g)).val.act K x = (Δ[n] ◁ θ) ≫ (e m g).val.act K x

/-- Single boundaries, including dimension one. -/
def Criterion (X : SSet.{u}) : Prop :=
  (∀ b : (∂Δ[1] : SSet.{u}) ⟶ X, (∃ g : Δ[1] ⟶ X, ∂Δ[1].ι ≫ g = b) ↔
    π₀.mk (yonedaEquiv (SSet.boundary.ι 1 ≫ b)) = π₀.mk (yonedaEquiv (SSet.boundary.ι 0 ≫ b))) ∧
  ∀ n (b : (∂Δ[n+2] : SSet.{u}) ⟶ X),
    (∃ g : Δ[n+2] ⟶ X, ∂Δ[n+2].ι ≫ g = b) ↔ (SSet.toTop.map b).hom.Nullhomotopic

abbrev point (A : SSet.{u}) := stdSimplex.isTerminalObj₀.from A
abbrev Circle : SSet.{0} := pushout ∂Δ[1].ι (point (∂Δ[1] : SSet.{0}))

/-- Mixed shape and four-edge spine. -/
noncomputable abbrev glueEdge {X : SSet.{0}} (v : (Δ[0] : SSet.{0}) ⟶ X) (j : Fin 2) : SSet.{0} :=
  pushout v (stdSimplex.δ j : (Δ[0] : SSet.{0}) ⟶ Δ[1])
namespace glueEdge
variable {X : SSet.{0}} (v : (Δ[0] : SSet.{0}) ⟶ X) (j : Fin 2)
noncomputable abbrev old : X ⟶ glueEdge v j := pushout.inl _ _
noncomputable abbrev edge : (Δ[1] : SSet.{0}) ⟶ glueEdge v j := pushout.inr _ _
end glueEdge
noncomputable abbrev Pinched : SSet.{0} :=
  pushout (stdSimplex.δ 0 : (Δ[1] : SSet.{0}) ⟶ Δ[2]) (point Δ[1])
namespace Pinched
noncomputable abbrev tri : (Δ[2] : SSet.{0}) ⟶ Pinched := pushout.inl _ _
noncomputable abbrev tgt : (Δ[0] : SSet.{0}) ⟶ Pinched := pushout.inr _ _
noncomputable abbrev src : (Δ[0] : SSet.{0}) ⟶ Pinched :=
  stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ tri
end Pinched
noncomputable abbrev Mixed : SSet.{0} := glueEdge (Pinched.tgt ≫ glueEdge.old Pinched.src 0) 1
noncomputable abbrev Spine2 : SSet.{0} := glueEdge (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) 1
noncomputable abbrev Spine3 : SSet.{0} := glueEdge (stdSimplex.δ 0 ≫ glueEdge.edge _ 1 :
  (Δ[0] : SSet.{0}) ⟶ Spine2) 1
noncomputable abbrev Spine : SSet.{0} := glueEdge (stdSimplex.δ 0 ≫ glueEdge.edge _ 1 :
  (Δ[0] : SSet.{0}) ⟶ Spine3) 1

/-- R54. Index r is the unused native face n+2+r of a horn in dimension n+1. -/
structure DecoratedFill (X : SSet.{0}) where
  fill : ∀ {n : ℕ} {i : Fin (n + 2)}, ((Λ[n + 1, i] : SSet.{0}) ⟶ X) → (ℕ → X _⦋n⦌) →
    ((Δ[n + 1] : SSet.{0}) ⟶ X)
  fill_spec : ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ X) (e : ℕ → X _⦋n⦌),
    (SSet.horn.{0} (n + 1) i).ι ≫ fill h e = h

def DecoratedStrict {X Y : SSet.{0}} (f : X ⟶ Y) (D : DecoratedFill X) (D' : DecoratedFill Y) :
    Prop :=
  ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ X) (e : ℕ → X _⦋n⦌),
    D.fill h e ≫ f = D'.fill (h ≫ f) (fun j => f.app _ (e j))

def FreeExtras (A X : SSet.{0}) (j : A ⟶ X) (D : DecoratedFill X) : Prop :=
  Mono j ∧ anodyneExtensions j ∧ KanComplex X ∧
  ∀ (K : SSet.{0}) (E : DecoratedFill K) (x : A ⟶ K),
    ∃! f : X ⟶ K, DecoratedStrict f D E ∧ j ≫ f = x

section
variable {X Y : SSet.{0}} {a b : X _⦋0⦌} {c d : Y _⦋0⦌}
def onLeft (f : X ⟶ Y) (u : f.app _ a = c) (v : f.app _ b = d) :
    LMap X a b ⟶ LMap Y c d where
  app m := ↾fun z => ⟨f.app _ z.val, by
    obtain ⟨l,r⟩ := z.property
    constructor
    · change Y.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len+1⦌ 0).op (f.app _ z.val) = c
      erw [← NatTrans.naturality_apply, l,u]
    · change Y.map (SimplexCategory.δ (n := m.unop.len) 0).op (f.app _ z.val) =
        Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op d
      erw [← NatTrans.naturality_apply,r,NatTrans.naturality_apply,v]⟩
  naturality j k g := by ext s; apply Subtype.ext; exact NatTrans.naturality_apply f (shiftHom g.unop).op s.val

end

def fixedVertices {Y : SSet.{0}} (y₀ : Y _⦋0⦌) : Y.Subcomplex where
  obj m := {s | ∀ j : Fin (m.unop.len + 1), Y.map (SimplexCategory.const ⦋0⦌ m.unop j).op s = y₀}
  map {m m'} θ s hs j := by
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp, SimplexCategory.const_comp]
    exact hs _

abbrev pt {T : TopCat.{0}} (x : T) : (TopCat.toSSet.obj T) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm x


/- R48–49. Defects measured at a common labelled composite. -/
section
open CategoryTheory.Bicategory
universe v w
variable {B : Type u} [Bicategory.{w,v} B] {a b c d : B}
variable {x X : a ⟶ b} {y Y : b ⟶ c} {z Z : c ⟶ d}
  {p P : a ⟶ c} {q Q : b ⟶ d} {r R : a ⟶ d}

def faceDefect (s : p ≅ x ≫ y) (i : x ≅ X) (j : y ≅ Y) (l : p ≅ P)
    (t : X ≫ Y ⟶ P) : p ⟶ p :=
  s.hom ≫ i.hom ▷ y ≫ X ◁ j.hom ≫ t ≫ l.inv

def hatLeft (s : r ≅ p ≫ z) (f : p ⟶ p) : r ⟶ r :=
  s.hom ≫ f ▷ z ≫ s.inv

def hatRight (s : r ≅ x ≫ q) (f : q ⟶ q) : r ⟶ r :=
  s.hom ≫ x ◁ f ≫ s.inv
end
end Paper
end
