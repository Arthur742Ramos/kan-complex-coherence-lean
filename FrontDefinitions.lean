module
public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore
@[expose] public section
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
