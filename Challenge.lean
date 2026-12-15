module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver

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

/-- R10. For every native Kan complex the ordered chosen-horn equations of `Recipe` determine
the recipe uniquely, and it exists; for a recipe, the unitor equations of `Units` determine the
unitors uniquely. In particular the recipe `R K` of `witnesses` is the only recipe on `K`. -/
theorem unique (K : KanComplex) :
    Nonempty (Recipe K) ∧ (∀ A B : Recipe K, A = B) ∧ ∀ (A : Recipe K) (u v : Units K A), u = v := by sorry

/-- R08–13. There exist a recipe family `R` and families of tetrahedra `M` and `P`, for the
mixed-whiskering diagram and the pentagon front face respectively, whose ordered faces are
prescribed relative to the chosen-horn recipe `R K`; and every `Strict` map preserves the
supplied families `M` and `P` exactly. The recipe operations appearing in these faces are
given by the explicit chosen-horn equations of `Recipe`, for every filler function, including
ones sensitive to the otherwise unused facets. The witness tetrahedra are only required to have
the prescribed faces: no chosen-filler equation is imposed on `M` or `P` themselves, they are
not asserted to be unique, and no naturality under arbitrary (non-`Strict`) maps is asserted. -/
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

/-- R10, R19–R21, R26–R27 (T6.3, first part). For each recipe on a native Kan complex, chosen unitors exist.
For every such choice of unitors the stated laws hold up to `Equal3`. The chosen inverse
inverts 2-cells, and every edge is invertible up to 2-cells. See `unique` for uniqueness. -/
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

open CategoryTheory Limits Simplicial SSet Opposite MonoidalClosed
universe u
namespace Paper

/-- R07. Ordinary means natural under every map of Kan complexes. -/
def Extends (A B : SSet.{u}) (i : A ⟶ B) : Prop :=
  ∃ w : ∀ (X : SSet.{u}) [KanComplex X], (A ⟶ X) → (B ⟶ X),
    (∀ (X Y : SSet.{u}) [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : A ⟶ X),
      w Y (x ≫ f) = w X x ≫ f) ∧
    ∀ (X : SSet.{u}) [KanComplex X] (x : A ⟶ X), i ≫ w X x = x

/-- R07. A horn inclusion `Λ[n+1,i] ⟶ Δ[n+1]` has a filler natural under every map of Kan
complexes (`Extends`) exactly when `n = 0`. In contrast, `Paper.Front.witnesses` asserts exact preservation
of the supplied witness families under `Strict` (chosen-filler preserving) maps. -/
theorem horns (n : ℕ) (i : Fin (n+2)) :
    Extends (Λ[n+1,i] : SSet.{u}) Δ[n+1] Λ[n+1,i].ι ↔ n = 0 := by sorry

end Paper
end
