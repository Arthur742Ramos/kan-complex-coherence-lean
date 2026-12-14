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
namespace HigherLambdaModel.Lambda.ExtensionalKan
structure SimplicialSet where
  Simplex : Nat → Type
  face : (n : Nat) → Nat → Simplex (n + 1) → Simplex n
  degen : (n : Nat) → Nat → Simplex n → Simplex (n + 1)
  face_degen0_eq : ∀ (σ : Simplex 0),
      face 0 0 (degen 0 0 σ) = σ
  face_degen0_succ : ∀ (σ : Simplex 0),
      face 0 1 (degen 0 0 σ) = σ
  face_face : ∀ (n : Nat) (σ : Simplex (n + 2)) {i j : Nat},
      i ≤ j → j ≤ n + 1 →
      face n i (face (n + 1) (j + 1) σ) = face n j (face (n + 1) i σ)
  face_degen_lt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat},
      i < j → j ≤ n + 1 →
      face (n + 1) i (degen (n + 1) j σ) = degen n (j - 1) (face n i σ)
  face_degen_eq : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat},
      i ≤ n + 1 →
      face (n + 1) i (degen (n + 1) i σ) = σ
  face_degen_succ : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat},
      i ≤ n + 1 →
      face (n + 1) (i + 1) (degen (n + 1) i σ) = σ
  face_degen_gt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat},
      j + 1 < i → i ≤ n + 2 →
      face (n + 1) i (degen (n + 1) j σ) = degen n j (face n (i - 1) σ)
  degen_degen : ∀ (n : Nat) (σ : Simplex n) {i j : Nat},
      i ≤ j → j ≤ n →
      degen (n + 1) (j + 1) (degen n i σ) = degen (n + 1) i (degen n j σ)

abbrev SimplicialSet.Obj (S : SimplicialSet) : Type := S.Simplex 0
structure Horn (S : SimplicialSet) (n missing : Nat) where
  missing_le : missing ≤ n + 1
  facet : ∀ (i : Nat), i ≠ missing → S.Simplex n
  compatibility :
    match n with
    | 0 => True
    | m + 1 =>
        ∀ {i j : Nat} (_hi : i ≤ n + 1) (_hj : j ≤ n + 1)
          (hmi : i ≠ missing) (hmj : j ≠ missing),
          i < j →
          S.face m i (facet j hmj) = S.face m (j - 1) (facet i hmi)
structure KanComplex extends SimplicialSet where
  fill : ∀ {n missing : Nat}, Horn toSimplicialSet n missing → Simplex (n + 1)
  fill_spec : ∀ {n missing : Nat} (Λ : Horn toSimplicialSet n missing)
      {i : Nat} (_hi : i ≤ n + 1) (hmi : i ≠ missing),
      face n i (fill Λ) = Λ.facet i hmi

structure KanComplex.PathSpace (K : KanComplex) (a b : K.Obj) where
  simplex : K.Simplex 1
  source : K.face 0 1 simplex = a
  target : K.face 0 0 simplex = b

def KanComplex.reflPath (K : KanComplex) (a : K.Obj) : K.PathSpace a a where
  simplex := K.degen 0 0 a
  source := K.face_degen0_succ a
  target := K.face_degen0_eq a
structure KanComplex.Triangle (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (m : K.PathSpace a c) (q : K.PathSpace b c) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = q.simplex
  face1 : K.face 1 1 simplex = m.simplex
  face2 : K.face 1 2 simplex = p.simplex
structure KanComplex.Path2 (K : KanComplex) {a b : K.Obj}
    (p q : K.PathSpace a b) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = (K.reflPath b).simplex
  face1 : K.face 1 1 simplex = q.simplex
  face2 : K.face 1 2 simplex = p.simplex
end HigherLambdaModel.Lambda.ExtensionalKan

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan

/-- All nonmissing facets are specified, including indices beyond the last face. -/
def Takes (K : KanComplex) {n : Nat} (k : Nat) (f : Nat → K.Simplex n) (x : K.Simplex (n+1)) : Prop :=
  ∃ H : Horn K.toSimplicialSet n k, x = K.fill H ∧ ∀ i h, H.facet i h = f i

def Row (K : KanComplex) (k : Nat) (a b c x : K.Simplex 2) : Prop :=
  ∃ H : Horn K.toSimplicialSet 2 k, x = K.face 2 k (K.fill H) ∧
    ∀ i h, H.facet i h = if i = 0 then a else if i = 3-k then b else c

def rho (K : KanComplex) (p : K.Simplex 1) := K.degen 1 1 p
def eps (K : KanComplex) (d : K.Obj) := rho K (K.degen 0 0 d)

/-- Operations of the two recipes, characterized by the ordered chosen-horn equations. -/
structure Recipe (K : KanComplex) where
  mul : ∀ {a b c}, K.PathSpace a b → K.PathSpace b c → K.PathSpace a c
  tau : ∀ {a b c}, K.PathSpace a b → K.PathSpace b c → K.Simplex 2
  triangle : ∀ {a b c} (p : K.PathSpace a b) (q : K.PathSpace b c),
    Takes K 1 (fun i => if i = 0 then q.simplex else p.simplex) (tau p q) ∧
    (mul p q).simplex = K.face 1 1 (tau p q)
  inv : ∀ {a b} {p q : K.PathSpace a b}, K.Path2 p q → K.Path2 q p
  inverse : ∀ {a b} {p q : K.PathSpace a b} (f : K.Path2 p q),
    Row K 1 (eps K b) (rho K p.simplex) f.simplex (inv f).simplex
  vert : ∀ {a b} {p q r : K.PathSpace a b}, K.Path2 p q → K.Path2 q r → K.Path2 p r
  vertical : ∀ {a b} {p q r : K.PathSpace a b} (f : K.Path2 p q) (g : K.Path2 q r),
    Row K 2 (eps K b) g.simplex f.simplex (vert f g).simplex
  wl : ∀ {a b c} (p : K.PathSpace a b) {q r : K.PathSpace b c}, K.Path2 q r → K.Path2 (mul p q) (mul p r)
  left : ∀ {a b c} (p : K.PathSpace a b) {q r : K.PathSpace b c} (f : K.Path2 q r),
    Row K 1 f.simplex (tau p r) (tau p q) (wl p f).simplex
  U : ∀ {a b c} {p q : K.PathSpace a b}, K.Path2 p q → K.PathSpace b c → K.Simplex 2
  wr : ∀ {a b c} {p q : K.PathSpace a b}, K.Path2 p q → ∀ r : K.PathSpace b c, K.Path2 (mul p r) (mul q r)
  right : ∀ {a b c} {p q : K.PathSpace a b} (f : K.Path2 p q) (r : K.PathSpace b c),
    Row K 2 (K.degen 1 0 r.simplex) (tau p r) (inv f).simplex (U f r) ∧
    Row K 1 (rho K r.simplex) (tau q r) (U f r) (wr f r).simplex
  V : ∀ {a b c d}, K.PathSpace a b → K.PathSpace b c → K.PathSpace c d → K.Simplex 2
  assoc : ∀ {a b c d} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d),
    K.Path2 (mul (mul p q) r) (mul p (mul q r))
  association : ∀ {a b c d} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d),
    Row K 2 (tau q r) (tau (mul p q) r) (tau p q) (V p q r) ∧
    Row K 1 (rho K (mul q r).simplex) (tau p (mul q r)) (V p q r) (assoc p q r).simplex
  front : ∀ {a b c d e}, K.PathSpace a b → K.PathSpace b c → K.PathSpace c d → K.PathSpace d e → K.Simplex 2
  backs : ∀ {a b c d e} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e),
    ∃ w outer inner,
      Row K 1 (tau r s) (tau q (mul r s)) (tau q r) w ∧
      Row K 2 (tau q (mul r s)) (V (mul p q) r s) (tau p q) outer ∧
      Row K 2 w (U (assoc p q r) s) (tau p (mul q r)) inner ∧
      ∃ T, Takes K 0 (fun i => if i = 1 then rho K (mul (mul (mul p q) r) s).simplex
        else if i = 2 then outer else inner) T ∧ front p q r s = K.face 2 0 T

/-- Every matched pair of horns gets matched chosen fillers. -/
structure Strict (K L : KanComplex) where
  map : ∀ n, K.Simplex n → L.Simplex n
  face : ∀ n i x, i ≤ n+1 → map n (K.face n i x) = L.face n i (map (n+1) x)
  degen : ∀ n i x, i ≤ n → map (n+1) (K.degen n i x) = L.degen n i (map n x)
  fill : ∀ {n m} (H : Horn K.toSimplicialSet n m) (G : Horn L.toSimplicialSet n m),
    (∀ i h, G.facet i h = map n (H.facet i h)) → map (n+1) (K.fill H) = L.fill G

variable {K L : KanComplex}
def Strict.edge (F : Strict K L) {a b} (p : K.PathSpace a b) :
    L.PathSpace (F.map 0 a) (F.map 0 b) where
  simplex := F.map 1 p.simplex
  source := (F.face 0 1 _ (Nat.le_refl _)).symm.trans (congrArg _ p.source)
  target := (F.face 0 0 _ (Nat.zero_le _)).symm.trans (congrArg _ p.target)

def Strict.cell (F : Strict K L) {a b} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    L.Path2 (F.edge p) (F.edge q) where
  simplex := F.map 2 η.simplex
  face0 := (F.face 1 0 _ (Nat.zero_le _)).symm.trans
    ((congrArg (F.map 1) η.face0).trans (F.degen 0 0 b (Nat.zero_le _)))
  face1 := (F.face 1 1 _ (by decide)).symm.trans (congrArg _ η.face1)
  face2 := (F.face 1 2 _ (Nat.le_refl _)).symm.trans (congrArg _ η.face2)

def Faces (K : KanComplex) (T : K.Simplex 3) (a b c d : K.Simplex 2) : Prop :=
  K.face 2 0 T = a ∧ K.face 2 1 T = b ∧ K.face 2 2 T = c ∧ K.face 2 3 T = d

/-- R08. Parallel 2-cells are identified by a 3-simplex whose outer faces are the
degeneracies `s₁s₀b` and `s₁p`, in the face order of `Path2`. -/
def Equal3 (K : KanComplex) {a b} {p q : K.PathSpace a b} (η θ : K.Path2 p q) : Prop :=
  ∃ T, Faces K T (eps K b) θ.simplex η.simplex (rho K p.simplex)

/-- R10. The unitors are the chosen comparisons (missing `d₁`) with `s₀p` and `s₁p`. -/
structure Units (K : KanComplex) (A : Recipe K) where
  lam : ∀ {a b} (p : K.PathSpace a b), K.Path2 (A.mul (K.reflPath a) p) p
  rh : ∀ {a b} (p : K.PathSpace a b), K.Path2 (A.mul p (K.reflPath b)) p
  left : ∀ {a b} (p : K.PathSpace a b),
    Row K 1 (rho K p.simplex) (K.degen 1 0 p.simplex) (A.tau (K.reflPath a) p) (lam p).simplex
  right : ∀ {a b} (p : K.PathSpace a b),
    Row K 1 (eps K b) (rho K p.simplex) (A.tau p (K.reflPath b)) (rh p).simplex

end Paper.Front

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan

/-- R08–13. Both faces use the precise chosen horns above, for every choice,
including choices sensitive to the otherwise unused facets. -/
theorem witnesses :
    ∃ (R : ∀ K, Recipe K)
      (M : ∀ (K : KanComplex) {a b c d}, K.PathSpace a b → ∀ {q t : K.PathSpace b c},
        K.Path2 q t → K.PathSpace c d → K.Simplex 3)
      (P : ∀ (K : KanComplex) {a b c d e}, K.PathSpace a b → K.PathSpace b c →
        K.PathSpace c d → K.PathSpace d e → K.Simplex 3),
    (∀ (K : KanComplex) {a b c d} (p : K.PathSpace a b) {q t : K.PathSpace b c}
      (η : K.Path2 q t) (r : K.PathSpace c d),
      let A := R K
      Faces K (M K p η r) (eps K d)
        (A.vert (A.assoc p q r) (A.vert (A.wl p (A.wr η r)) (A.inv (A.assoc p t r)))).simplex
        (A.wr (A.wl p η) r).simplex (rho K (A.mul (A.mul p q) r).simplex)) ∧
    (∀ (K : KanComplex) {a b c d e} (p : K.PathSpace a b) (q : K.PathSpace b c)
      (r : K.PathSpace c d) (s : K.PathSpace d e),
      let A := R K
      let t := rho K (A.mul q (A.mul r s)).simplex
      Faces K (P K p q r s) (eps K e) t (A.front p q r s) t) ∧
    ∀ (K L : KanComplex) (F : Strict K L),
      (∀ {a b c d} (p : K.PathSpace a b) {q t : K.PathSpace b c}
        (η : K.Path2 q t) (r : K.PathSpace c d),
        M L (F.edge p) (F.cell η) (F.edge r) = F.map 3 (M K p η r)) ∧
      ∀ {a b c d e} (p : K.PathSpace a b) (q : K.PathSpace b c)
        (r : K.PathSpace c d) (s : K.PathSpace d e),
        P L (F.edge p) (F.edge q) (F.edge r) (F.edge s) = F.map 3 (P K p q r s) := by sorry

/-- R10, R19–R21, R26–R27 (T6.3, first part). For every native Kan complex, the chosen
recipes and the (existing, unique) chosen unitors satisfy every bicategory axiom up to `Equal3`; 2-cells are invertible
by the chosen inverse and every edge is invertible up to 2-cells, so this is a bigroupoid. -/
theorem bigroupoid (K : KanComplex) (A : Recipe K) :
    Nonempty (Units K A) ∧ ∀ u : Units K A,
    (∀ {a b} {p q : K.PathSpace a b}, Equivalence (Equal3 K (p := p) (q := q))) ∧
    (∀ {a b} {p q r : K.PathSpace a b} {η η' : K.Path2 p q} {θ θ' : K.Path2 q r},
      Equal3 K η η' → Equal3 K θ θ' → Equal3 K (A.vert η θ) (A.vert η' θ')) ∧
    (∀ {a b} {p q r s : K.PathSpace a b} (η : K.Path2 p q) (θ : K.Path2 q r) (ι : K.Path2 r s),
      Equal3 K (A.vert (A.vert η θ) ι) (A.vert η (A.vert θ ι))) ∧
    (∀ {a b} {p q : K.PathSpace a b} (η : K.Path2 p q) (i : K.Path2 p p) (j : K.Path2 q q),
      i.simplex = rho K p.simplex → j.simplex = rho K q.simplex →
      Equal3 K (A.vert i η) η ∧ Equal3 K (A.vert η j) η ∧
      Equal3 K (A.vert η (A.inv η)) i ∧ Equal3 K (A.vert (A.inv η) η) j) ∧
    (∀ {a b c} (p : K.PathSpace a b) {q r : K.PathSpace b c} {η η' : K.Path2 q r},
      Equal3 K η η' → Equal3 K (A.wl p η) (A.wl p η')) ∧
    (∀ {a b c} {p q : K.PathSpace a b} {η η' : K.Path2 p q} (r : K.PathSpace b c),
      Equal3 K η η' → Equal3 K (A.wr η r) (A.wr η' r)) ∧
    (∀ {a b c} (p : K.PathSpace a b) {q r s : K.PathSpace b c} (η : K.Path2 q r)
      (θ : K.Path2 r s), Equal3 K (A.wl p (A.vert η θ)) (A.vert (A.wl p η) (A.wl p θ))) ∧
    (∀ {a b c} {p q s : K.PathSpace a b} (η : K.Path2 p q) (θ : K.Path2 q s)
      (r : K.PathSpace b c), Equal3 K (A.wr (A.vert η θ) r) (A.vert (A.wr η r) (A.wr θ r))) ∧
    (∀ {a b c} (p : K.PathSpace a b) (q : K.PathSpace b c) (i : K.Path2 q q)
      (j : K.Path2 (A.mul p q) (A.mul p q)), i.simplex = rho K q.simplex →
      j.simplex = rho K (A.mul p q).simplex → Equal3 K (A.wl p i) j) ∧
    (∀ {a b c} (p : K.PathSpace a b) (q : K.PathSpace b c) (i : K.Path2 p p)
      (j : K.Path2 (A.mul p q) (A.mul p q)), i.simplex = rho K p.simplex →
      j.simplex = rho K (A.mul p q).simplex → Equal3 K (A.wr i q) j) ∧
    (∀ {a b} {p q : K.PathSpace a b} (η : K.Path2 p q),
      Equal3 K (A.wl (K.reflPath a) η) (A.vert (u.lam p) (A.vert η (A.inv (u.lam q)))) ∧
      Equal3 K (A.wr η (K.reflPath b)) (A.vert (u.rh p) (A.vert η (A.inv (u.rh q))))) ∧
    (∀ {a b c d} (p : K.PathSpace a b) (q : K.PathSpace b c) {r r' : K.PathSpace c d}
      (η : K.Path2 r r'), Equal3 K (A.wl (A.mul p q) η)
        (A.vert (A.assoc p q r) (A.vert (A.wl p (A.wl q η)) (A.inv (A.assoc p q r'))))) ∧
    (∀ {a b c d} {p p' : K.PathSpace a b} (η : K.Path2 p p') (q : K.PathSpace b c)
      (r : K.PathSpace c d), Equal3 K (A.wr η (A.mul q r))
        (A.vert (A.inv (A.assoc p q r)) (A.vert (A.wr (A.wr η q) r) (A.assoc p' q r)))) ∧
    (∀ {a b c d} (p : K.PathSpace a b) {q q' : K.PathSpace b c} (η : K.Path2 q q')
      (r : K.PathSpace c d), Equal3 K (A.wr (A.wl p η) r)
        (A.vert (A.assoc p q r) (A.vert (A.wl p (A.wr η r)) (A.inv (A.assoc p q' r))))) ∧
    (∀ {a b c} {p q : K.PathSpace a b} {r s : K.PathSpace b c} (η : K.Path2 p q)
      (θ : K.Path2 r s), Equal3 K (A.vert (A.wr η r) (A.wl q θ)) (A.vert (A.wl p θ) (A.wr η s))) ∧
    (∀ {a b c d e} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d)
      (s : K.PathSpace d e), Equal3 K
        (A.vert (A.vert (A.wr (A.assoc p q r) s) (A.assoc p (A.mul q r) s)) (A.wl p (A.assoc q r s)))
        (A.vert (A.assoc (A.mul p q) r s) (A.assoc p q (A.mul r s)))) ∧
    (∀ {a b c} (p : K.PathSpace a b) (q : K.PathSpace b c),
      Equal3 K (A.vert (A.assoc p (K.reflPath b) q) (A.wl p (u.lam q))) (A.wr (u.rh p) q)) ∧
    ∀ {a b} (p : K.PathSpace a b), ∃ q : K.PathSpace b a,
      Nonempty (K.Path2 (A.mul p q) (K.reflPath a)) ∧ Nonempty (K.Path2 (A.mul q p) (K.reflPath b)) := by sorry

/-- R52 (Lemma B.1). Given the four fixed compatible shells `S`, `Γ`, `Y_s`, `Y_l`
(tetrahedra with the displayed ordered faces), a 3-cell from `P_s` to `P_l` exists iff
the front 2-cell `F` is identified with the identity 2-cell on `t`. -/
theorem shells (K : KanComplex) {a b c} {p : K.PathSpace a b} {t : K.PathSpace b c}
    {x y : K.PathSpace a c} (I O : K.Triangle p x t) (T : K.Triangle p y t)
    (F ι : K.Path2 t t) (Θ : K.Path2 x x) (Ps Pl : K.Path2 x y) (S Γ Ys Yl : K.Simplex 3)
    (hι : ι.simplex = rho K t.simplex)
    (hS : Faces K S F.simplex (rho K x.simplex) O.simplex I.simplex)
    (hΓ : Faces K Γ (rho K t.simplex) Θ.simplex O.simplex I.simplex)
    (hs : Faces K Ys (rho K t.simplex) Ps.simplex T.simplex O.simplex)
    (hl : Faces K Yl (rho K t.simplex) Pl.simplex T.simplex I.simplex) :
    Equal3 K Ps Pl ↔ Equal3 K F ι := by sorry
end Paper.Front

noncomputable section
namespace HigherLambdaModel.Lambda
inductive Term : Type where
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
namespace Term
def shift (d : Int) (c : Nat) : Term → Term
  | var n => if n < c then var n else var (Int.toNat (n + d))
  | app M N => app (shift d c M) (shift d c N)
  | lam M => lam (shift d (c + 1) M)
abbrev shift1 : Term → Term := shift 1 0
def subst (j : Nat) (N : Term) : Term → Term
  | var n =>
      if n = j then N
      else if n > j then var (n - 1)
      else var n
  | app M₁ M₂ => app (subst j N M₁) (subst j N M₂)
  | lam M => lam (subst (j + 1) (shift1 N) M)
abbrev subst0 (N : Term) (M : Term) : Term := subst 0 N M
def hasFreeVar (n : Nat) : Term → Bool
  | var m => m = n
  | app M N => hasFreeVar n M || hasFreeVar n N
  | lam M => hasFreeVar (n + 1) M
def closedAtDepth (d : Nat) : Term → Bool
  | var n => n < d
  | app M N => closedAtDepth d M && closedAtDepth d N
  | lam M => closedAtDepth (d + 1) M
def isClosed (t : Term) : Bool := closedAtDepth 0 t
def I : Term := lam (var 0)
def K : Term := lam (lam (var 1))
end Term
open Term
inductive BetaStep : Term → Term → Prop where
  | beta : ∀ M N, BetaStep (app (lam M) N) (subst0 N M)
  | appL : ∀ {M M' N}, BetaStep M M' → BetaStep (app M N) (app M' N)
  | appR : ∀ {M N N'}, BetaStep N N' → BetaStep (app M N) (app M N')
  | lam : ∀ {M M'}, BetaStep M M' → BetaStep (Term.lam M) (Term.lam M')
inductive EtaStep : Term → Term → Prop where
  | eta : ∀ M, ¬hasFreeVar 0 M = true → EtaStep (Term.lam (app M (var 0))) (shift (-1) 0 M)
  | appL : ∀ {M M' N}, EtaStep M M' → EtaStep (app M N) (app M' N)
  | appR : ∀ {M N N'}, EtaStep N N' → EtaStep (app M N) (app M N')
  | lam : ∀ {M M'}, EtaStep M M' → EtaStep (Term.lam M) (Term.lam M')
inductive BetaEtaStep : Term → Term → Prop where
  | beta : ∀ {M N}, BetaStep M N → BetaEtaStep M N
  | eta : ∀ {M N}, EtaStep M N → BetaEtaStep M N
inductive BetaEtaConv : Term → Term → Prop where
  | refl : ∀ M, BetaEtaConv M M
  | step : ∀ {M N P}, BetaEtaStep M N → BetaEtaConv N P → BetaEtaConv M P
  | stepInv : ∀ {M N P}, BetaEtaStep N M → BetaEtaConv N P → BetaEtaConv M P
end HigherLambdaModel.Lambda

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
open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.Term
theorem ordinary {A B : SSet.{u}} (i : A ⟶ B) :
    Extends A B i ↔ ∃ r : B ⟶ A, i ≫ r = 𝟙 A := by sorry

theorem horns (n : ℕ) (i : Fin (n+2)) :
    Extends (Λ[n+1,i] : SSet.{u}) Δ[n+1] Λ[n+1,i].ι ↔ n = 0 := by sorry

/-- R35. No extensionality or nonemptiness assumption. -/
theorem full (X : Type u) :
    (∃ (F : X → X → X) (G : (X → X) → X), ∀ f, F (G f) = f) ↔ Nonempty (Unique X) := by sorry

/-- R44. The mapping complex is the full internal hom. -/
theorem diagonal (X : SSet.{u}) [hx : KanComplex X] :
    (∃ e : X ⟶ (ihom X).obj X, Function.Surjective (mapπ₀ e)) ↔
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (SSet.const x)) := by sorry

theorem components {X : SSet.{u}} (h : Ordered X)
    (p : SSet.toTop.obj (core X : SSet.{u})) : ContractibleSpace (pathComponent p) := by sorry

/-- R41. Applies separately to every stage and to the limit when it satisfies Ordered. -/
theorem positive {X : SSet.{u}} (h : Ordered X)
    (p : SSet.toTop.obj (core X : SSet.{u})) (m : ℕ) (hm : 0 < m) :
    Subsingleton (HomotopyGroup (Fin m) (SSet.toTop.obj (core X : SSet.{u})) p) := by sorry

theorem boundarySphere (n : ℕ) :
    Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1) ≃ₜ
      SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) := by sorry

theorem noBoundarySummand {X : SSet.{0}} (h : Ordered X) (n : ℕ) :
    IsEmpty ((core X : SSet.{0}) ≅
      (TopCat.toSSet.obj (SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) ⨿ Δ[0])) := by sorry

/-- R01–03, R05. Free extension, strict representability and obstruction on the original input. -/
theorem chosen (A : SSet.{0}) :
    ∃ (F : Choice.{0}) (j : A ⟶ F.X), Universal A F j ∧ Represents A F j ∧ Parametric F j ∧ Criterion F.X ∧
      (∀ n (b : (∂Δ[n] : SSet.{0}) ⟶ F.X), KanComplex (Fiber b) ∧
        (WeakPoint A → (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from (Fiber b)))) ∧
      ((∀ n, AllExtend F.X n) ↔ WeakPoint A) ∧
      (AllExtend F.X 1 ↔ Subsingleton (π₀ A)) ∧
      ∀ n, AllExtend F.X (n+2) ↔
        ∀ x : SSet.toTop.obj A, Subsingleton (π_ (n+1) (SSet.toTop.obj A) x) := by sorry

/-- R44. A homotopy right inverse suffices. -/
theorem retract (X : SSet.{u}) [hx : KanComplex X] :
    (∃ (e : X ⟶ (ihom X).obj X) (a : (ihom X).obj X ⟶ X),
      Nonempty (SSet.Homotopy (a ≫ e) (𝟙 _))) ↔
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (SSet.const x)) := by sorry

/-- R40. The comparison triangle is oriented with source degeneracy. -/
theorem comparisons {X : SSet.{u}} (h : Ordered X) :
    KanComplex (core X : SSet.{u}) ∧
    ∀ (x y : (core X : SSet.{u}) _⦋0⦌),
      let W := LMap (core X : SSet.{u}) x y
      ∀ p q : W _⦋0⦌, (∃ a : W _⦋1⦌, W.δ 1 a = p ∧ W.δ 0 a = q) ∧
        ∀ a b : W _⦋1⦌, W.δ 1 a = p → W.δ 0 a = q → W.δ 1 b = p → W.δ 0 b = q →
        ∃ t : W _⦋2⦌, W.δ 0 t = b ∧ W.δ 1 t = a ∧ W.δ 2 t = W.σ 0 p := by sorry

/-- R42. Every map from a Kan complex to a poset nerve factors through the discrete subobject. -/
theorem poset (P : Type u) [hp : PartialOrder P] :
    let D : SSet.{u} := (Functor.const _).obj P
    KanComplex D ∧ ∃ i : D ⟶ nerve P, (∀ m (p : P), i.app m p = ((Functor.const (Fin (m.unop.len+1))).obj p : (nerve P).obj m)) ∧
      (∀ m, Function.Injective (i.app m)) ∧
      ∀ (K : SSet.{u}) [hk : KanComplex K] (g : K ⟶ nerve P), ∃ f : K ⟶ D, f ≫ i = g := by sorry

/-- R11 and R13 input shapes. -/
theorem shapes : WeakPoint Mixed ∧ WeakPoint Spine := by sorry

/-- R06. The three specified edges do not bound. Every tetrahedral boundary does. -/
theorem circleExample :
    ∃ (F : Choice.{0}) (j : Circle ⟶ F.X), Universal Circle F j ∧
      AllExtend F.X 3 ∧ ∃ b : (∂Δ[2] : SSet.{0}) ⟶ F.X,
        let e := point (Δ[1] : SSet.{0}) ≫ (pushout.inr _ _ : Δ[0] ⟶ Circle) ≫ j
        (∀ i : Fin 3, SSet.boundary.ι i ≫ b =
          ![e,e,(pushout.inl _ _ : Δ[1] ⟶ Circle) ≫ j] i) ∧
        ¬ ∃ g : Δ[2] ⟶ F.X, ∂Δ[2].ι ≫ g = b := by sorry

theorem decorated :
    (∀ K : Choice.{0}, ∃ D : DecoratedFill K.X, ∀ {n} {i : Fin (n+2)}
      (h : (Λ[n+1,i] : SSet.{0}) ⟶ K.X) e, D.fill h e = K.fill h) ∧
    (∀ A : SSet.{0}, ∃ X j D, FreeExtras A X j D) ∧
    ∃ (A X : SSet.{0}) (j : A ⟶ X) (D : DecoratedFill X), FreeExtras A X j D ∧
      ∃ (h : (Λ[1,0] : SSet.{0}) ⟶ X) (e e' : ℕ → X _⦋0⦌), D.fill h e ≠ D.fill h e' := by sorry

/-- R36. Closed normal forms remain distinct under the full conversion relation. -/
theorem separation :
    I.isClosed ∧ K.isClosed ∧ (∀ N, ¬ BetaEtaStep I N) ∧
      (∀ N, ¬ BetaEtaStep K N) ∧ ¬ BetaEtaConv I K := by sorry

/-- R45. The surjection q presents exactly the open-term quotient. An interpretation
class is described by its equality predicates, indexed by all of its models. -/
theorem lambdaCarrier :
    ∃ (ren : (ℕ → ℕ) → Term → Term) (sub : (ℕ → Term) → Term → Term)
      (extend : Term → (ℕ → Term) → ℕ → Term),
      (∀ f n, ren f (var n) = var (f n)) ∧
      (∀ f M N, ren f (app M N) = app (ren f M) (ren f N)) ∧
      (∀ (f g : ℕ → ℕ), g 0 = 0 → (∀ i, g (i+1) = f i + 1) → ∀ M, ren f (lam M) = lam (ren g M)) ∧
      (∀ x σ, extend x σ 0 = x ∧ ∀ i, extend x σ (i+1) = σ i) ∧
      (∀ σ n, sub σ (var n) = σ n) ∧
      (∀ σ M N, sub σ (app M N) = app (sub σ M) (sub σ N)) ∧
      (∀ σ M, sub σ (lam M) = lam (sub (extend (var 0) (ren Nat.succ ∘ σ)) M)) ∧
    ∃ (D : Type) (q : Term → D) (ev : D → D → D) (den : Term → (ℕ → D) → D),
      Function.Surjective q ∧ (∀ M N, q M = q N ↔ BetaEtaConv M N) ∧
      (∀ M N, ev (q M) (q N) = q (app M N)) ∧ Function.Injective ev ∧
      (¬ Function.Surjective ev) ∧
      (∀ M (σ : ℕ → Term), den M (q ∘ σ) = q (sub σ M)) ∧
      (∀ M ρ (τ : ℕ → D), (∀ i, τ (i+1) = ρ i) → ev (den (lam M) ρ) (τ 0) = den M τ) ∧
      ∀ (ι : Type) (E : ι → Term → Term → Prop),
        (∀ i M N, BetaEtaConv M N → E i M N) →
        (∃ i, ∀ M N, E i M N ↔ ∀ ρ, den M ρ = den N ρ) →
        ∀ M N, (∀ i, E i M N) ↔ BetaEtaConv M N := by sorry

/-- R14–15. The map is induced by the realization unit, with both endpoints fixed. -/
theorem endpoints {X : SSet.{0}} [hx : KanComplex X] (a b : X _⦋0⦌) :
    let f := onLeft (sSetTopAdj.unit.app X) (a := a) (b := b) rfl rfl
    ∃ g, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 _)) := by sorry

theorem singularPaths {T : TopCat.{0}} (x y : T) :
    Nonempty (LMap (TopCat.toSSet.obj T) (pt x) (pt y) ≅
      TopCat.toSSet.obj (TopCat.of (_root_.Path x y))) := by sorry

/-- R32. The comparison is multiplicative and induced by evaluation, on representatives. -/
theorem singularGroups {T : TopCat.{0}} (x : T) :
    let B := fixedVertices (pt x)
    let K := B.toSSet
    let R := SSet.toTop.obj K
    let ev : R ⟶ T := (sSetTopAdj.homEquiv _ _).symm B.ι
    KanComplex K ∧ ∃ a : K _⦋0⦌, a.val = pt x ∧
      Nonempty (LMap K a a ≅ TopCat.toSSet.obj (TopCat.of (_root_.Path x x))) ∧
      let v := TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ a)
      ∃ e : ev v = x, ∀ n, ∃ φ : π_ (n+1) R v ≃* π_ (n+1) T x,
        ∀ p : Ω^ (Fin (n+1)) R v, φ ⟦p⟧ =
          ⟦(⟨ev.hom.comp p.val,fun t ht => (congrArg ev (p.property t ht)).trans e⟩ :
            Ω^ (Fin (n+1)) T x)⟧ := by sorry

/-- R43. Both terminal evaluations in the presheaf formula. -/
theorem presheaf (S : SSet.{u}) :
    Nonempty ((core ((ihom (Δ[0] : SSet.{u})).obj
      ((ihom (Δ[0] : SSet.{u}).op).obj S)) : SSet.{u}) ≅ (core S : SSet.{u})) := by sorry

/-- R41. Even an injection of the underlying sets of top groups is impossible. -/
theorem noSurvival {X : SSet.{0}} (h : Ordered X) (n : ℕ)
    (p : SSet.toTop.obj (core X : SSet.{0})) :
    ∃ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1,
      ¬ ∃ f : π_ (n+1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1) s →
        π_ (n+1) (SSet.toTop.obj (core X : SSet.{0})) p, Function.Injective f := by sorry

section
open CategoryTheory.Bicategory
universe v w
variable {B : Type u} [bic : Bicategory.{w,v} B] {a b c d : B}
variable {x X : a ⟶ b} {y Y : b ⟶ c} {z Z : c ⟶ d}
  {p P : a ⟶ c} {q Q : b ⟶ d} {r R : a ⟶ d}
theorem faceDefect_equation
    (i : x ≅ X) (j : y ≅ Y) (k : z ≅ Z) (l : p ≅ P) (m : q ≅ Q) (n : r ≅ R)
    (s : p ≅ x ≫ y) (t : q ≅ y ≫ z) (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (A : X ≫ Y ⟶ P) (D : Y ≫ Z ⟶ Q) (C : P ≫ Z ⟶ R) (E : X ≫ Q ⟶ R)
    (schedule : s.inv ▷ z ≫ u.inv = (α_ x y z).hom ≫ x ◁ t.inv ≫ v.inv)
    (tet : A ▷ Z ≫ C = (α_ X Y Z).hom ≫ X ◁ D ≫ E) :
    hatLeft u (faceDefect s i j l A) ≫ faceDefect u l k n C =
    hatRight v (faceDefect t j k m D) ≫ faceDefect v i m n E := by sorry
theorem defect_propagation (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (hz : Function.Injective (fun f : p ⟶ p => f ▷ z))
    (hx : Function.Injective (fun f : q ⟶ q => x ◁ f))
    (A : p ⟶ p) (D : q ⟶ q) (C E : r ⟶ r)
    (h : hatLeft u A ≫ C = hatRight v D ≫ E) :
    (D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → A = 𝟙 _) ∧
    (A = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → D = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → E = 𝟙 _ → C = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _) := by sorry
end

end Paper
end
