module
public import PaperDefinitions
import AllProofs
public import FrontDefinitions

public section
noncomputable section
open CategoryTheory Limits Simplicial SSet Opposite MonoidalClosed
open MonoidalCategory CartesianMonoidalCategory
open scoped Topology Topology.Homotopy
universe u
namespace Paper
theorem horns (n : ℕ) (i : Fin (n+2)) :
    Extends (Λ[n+1,i] : SSet.{u}) Δ[n+1] Λ[n+1,i].ι ↔ n = 0 := by
  rw [← NaturalCoherence.BareOrdNatOp.exists_hornFiller_iff_eq_zero.{u} n i]
  exact ⟨fun ⟨w,h,e⟩ => ⟨⟨w,h⟩,e⟩, fun ⟨w,e⟩ => ⟨w.op,w.nat,e⟩⟩

end Paper
end

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan
set_option maxHeartbeats 1600000
private def underlying {K L : KanComplex} (F : Strict K L) : NaturalCoherence.NKan.Hom K L :=
  ⟨F.map,F.face,F.degen,fun H => F.fill H _ (fun _ _ => rfl)⟩

private def actual (K : KanComplex) : Recipe K where
  mul := K.compPath
  tau p q := (K.compTriangle p q).simplex
  triangle p q := ⟨⟨K.compHorn p q,rfl,fun _ _ => rfl⟩,rfl⟩
  inv := K.symmPath2
  inverse f := ⟨_,rfl,fun _ _ => rfl⟩
  vert := K.transPath2
  vertical f g := ⟨_,rfl,fun _ _ => rfl⟩
  wl := K.whiskerLeftPath2
  left := by intro a b c p q r f; exact ⟨K.whiskerLeftHorn p f,rfl,fun _ _ => rfl⟩
  U f r := (K.whiskerRightTriangle f r).simplex
  wr := K.whiskerRightPath2
  right f r := ⟨⟨_,rfl,fun _ _ => rfl⟩,⟨_,rfl,fun _ _ => rfl⟩⟩
  V p q r := (K.assocTriangle p q r).simplex
  assoc := K.associatorPath2
  association p q r := ⟨⟨_,rfl,fun _ _ => rfl⟩,⟨_,rfl,fun _ _ => rfl⟩⟩
  front p q r s := (K.pentagonInnerRightFrontPath2 p q r s).simplex
  backs p q r s :=
    ⟨(K.whiskerLeftCompTriangle q r s).simplex,(K.pentagonRightBackTriangle p q r s).simplex,
      (K.pentagonInnerBackTriangle p q r s).simplex,
      ⟨K.whiskerLeftCompHorn q r s,rfl,fun _ _ => rfl⟩,
      ⟨K.pentagonRightBackHorn p q r s,rfl,fun _ _ => rfl⟩,
      ⟨K.pentagonInnerBackHorn p q r s,rfl,fun _ _ => rfl⟩,
      _,⟨K.pentagonInnerRightReflHorn p q r s,rfl,fun _ _ => rfl⟩,rfl⟩
end Paper.Front

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan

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
        P L (F.edge p) (F.edge q) (F.edge r) (F.edge s) = F.map 3 (P K p q r s) := by
  refine ⟨actual,fun K _ _ _ _ p _ _ η r => (K.mixedWitness_native p η r).simplex,
    fun K _ _ _ _ _ p q r s => (NaturalCoherence.NKan.frontSeedFS2Explicit K p q r s).simplex,?_,?_,?_⟩
  · intro K a b c d p q t η r
    let w := K.mixedWitness_native p η r
    exact ⟨w.face0,w.face1,w.face2,w.face3⟩
  · intro K a b c d e p q r s
    let w := NaturalCoherence.NKan.frontSeedFS2Explicit K p q r s
    exact ⟨w.face0,w.face1,w.face2,w.face3⟩
  · intro K L F
    constructor
    · intro a b c d p q t η r
      exact (underlying F).mixedWitness_native_map p η r
    · intro a b c d e p q r s
      exact (underlying F).frontSeedFS2Explicit_map p q r s
end Paper.Front

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan
section Bigroupoid
variable {K : KanComplex}

private theorem horn_ext {n k : Nat} {H G : Horn K.toSimplicialSet n k}
    (h : ∀ i hi, H.facet i hi = G.facet i hi) : H = G := by
  obtain ⟨m, f, c⟩ := H
  obtain ⟨m', f', c'⟩ := G
  have : f = f' := funext fun i => funext fun hi => h i hi
  subst this
  rfl

private theorem takes_unique {n k : Nat} {f : Nat → K.Simplex n} {x y : K.Simplex (n+1)}
    (hx : Takes K k f x) (hy : Takes K k f y) : x = y := by
  obtain ⟨H, rfl, hH⟩ := hx
  obtain ⟨G, rfl, hG⟩ := hy
  rw [horn_ext fun i hi => (hH i hi).trans (hG i hi).symm]

private theorem row_unique {k : Nat} {a b c x y : K.Simplex 2}
    (hx : Row K k a b c x) (hy : Row K k a b c y) : x = y := by
  obtain ⟨H, rfl, hH⟩ := hx
  obtain ⟨G, rfl, hG⟩ := hy
  rw [horn_ext fun i hi => (hH i hi).trans (hG i hi).symm]

private theorem path_ext {a b : K.Obj} {p q : K.PathSpace a b}
    (h : p.simplex = q.simplex) : p = q := by
  obtain ⟨s, _, _⟩ := p
  obtain ⟨t, _, _⟩ := q
  subst h
  rfl

private theorem path2_ext {a b : K.Obj} {p q : K.PathSpace a b} {x y : K.Path2 p q}
    (h : x.simplex = y.simplex) : x = y := by
  obtain ⟨s, _, _, _⟩ := x
  obtain ⟨t, _, _, _⟩ := y
  subst h
  rfl

private theorem recipe_eq (A : Recipe K) : A = actual K := by
  obtain ⟨mul, tau, tri, inv, inverse, vert, vertical, wl, left, U, wr, right, V, assoc,
    association, front, backs⟩ := A
  have h : @tau = @Recipe.tau K (actual K) := by
    funext a b c p q
    exact takes_unique (tri p q).1 ((actual K).triangle p q).1
  subst h
  have h : @mul = @Recipe.mul K (actual K) := by
    funext a b c p q
    exact path_ext ((tri p q).2.trans ((actual K).triangle p q).2.symm)
  subst h
  have h : @inv = @Recipe.inv K (actual K) := by
    funext a b p q f
    exact path2_ext (row_unique (inverse f) ((actual K).inverse f))
  subst h
  have h : @vert = @Recipe.vert K (actual K) := by
    funext a b p q r f g
    exact path2_ext (row_unique (vertical f g) ((actual K).vertical f g))
  subst h
  have h : @wl = @Recipe.wl K (actual K) := by
    funext a b c p q r f
    exact path2_ext (row_unique (left p f) ((actual K).left p f))
  subst h
  have h : @U = @Recipe.U K (actual K) := by
    funext a b c p q f r
    exact row_unique (right f r).1 ((actual K).right f r).1
  subst h
  have h : @wr = @Recipe.wr K (actual K) := by
    funext a b c p q f r
    exact path2_ext (row_unique (right f r).2 ((actual K).right f r).2)
  subst h
  have h : @V = @Recipe.V K (actual K) := by
    funext a b c d p q r
    exact row_unique (association p q r).1 ((actual K).association p q r).1
  subst h
  have h : @assoc = @Recipe.assoc K (actual K) := by
    funext a b c d p q r
    exact path2_ext (row_unique (association p q r).2 ((actual K).association p q r).2)
  subst h
  have h : @front = @Recipe.front K (actual K) := by
    funext a b c d e p q r s
    obtain ⟨w, o, i, hw, ho, hi, T, hT, e1⟩ := backs p q r s
    obtain ⟨w', o', i', hw', ho', hi', T', hT', e2⟩ := (actual K).backs p q r s
    obtain rfl := row_unique hw hw'
    obtain rfl := row_unique ho ho'
    obtain rfl := row_unique hi hi'
    obtain rfl := takes_unique hT hT'
    exact e1.trans e2.symm
  subst h
  rfl

private def actualUnits (K : KanComplex) : Units K (actual K) where
  lam := K.leftUnitorPath2
  rh := K.rightUnitorPath2
  left p := ⟨K.leftUnitorHorn p, rfl, fun _ _ => rfl⟩
  right p := ⟨K.rightUnitorHorn p, rfl, fun _ _ => rfl⟩

private theorem units_eq (u : Units K (actual K)) : u = actualUnits K := by
  obtain ⟨lam, rh, left, right⟩ := u
  have h : @lam = @Units.lam K (actual K) (actualUnits K) := by
    funext a b p
    exact path2_ext (row_unique (left p) ((actualUnits K).left p))
  subst h
  have h : @rh = @Units.rh K (actual K) (actualUnits K) := by
    funext a b p
    exact path2_ext (row_unique (right p) ((actualUnits K).right p))
  subst h
  rfl

open VerticalClasses in
private theorem e3 {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    Equal3 K η θ ↔ ofPath2 K η = ofPath2 K θ := by
  rw [equal_iff_path3]
  exact ⟨fun ⟨T, h0, h1, h2, h3⟩ => ⟨⟨T, h0, h1, h2, h3⟩⟩,
    fun ⟨P⟩ => ⟨P.simplex, P.face0, P.face1, P.face2, P.face3⟩⟩

open VerticalClasses in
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
      Nonempty (K.Path2 (A.mul p q) (K.reflPath a)) ∧ Nonempty (K.Path2 (A.mul q p) (K.reflPath b)) := by
  obtain rfl := recipe_eq A
  refine ⟨⟨actualUnits K⟩, fun u => ?_⟩
  obtain rfl := units_eq u
  refine ⟨⟨fun η => (e3 η η).2 rfl, fun h => (e3 _ _).2 ((e3 _ _).1 h).symm,
      fun h g => (e3 _ _).2 (((e3 _ _).1 h).trans ((e3 _ _).1 g))⟩,
    fun h g => (e3 _ _).2 (congrArg₂ (compose K) ((e3 _ _).1 h) ((e3 _ _).1 g)),
    fun η θ ι => (e3 _ _).2 (assoc K (ofPath2 K η) (ofPath2 K θ) (ofPath2 K ι)), ?_,
    fun p _ _ _ _ h => (e3 _ _).2 (congrArg (whiskerLeft K p) ((e3 _ _).1 h)),
    fun r h => (e3 _ _).2 (congrArg (fun x => whiskerRight K x r) ((e3 _ _).1 h)),
    fun p _ _ _ η θ => (e3 _ _).2 (whiskerLeft_compose K p (ofPath2 K η) (ofPath2 K θ)),
    fun η θ r => (e3 _ _).2 (whiskerRight_compose K (ofPath2 K η) (ofPath2 K θ) r), ?_, ?_,
    fun η => ⟨(e3 _ _).2 (leftUnitClass K (ofPath2 K η)),
      (e3 _ _).2 (rightUnitClass K (ofPath2 K η))⟩,
    fun p q _ _ η => (e3 _ _).2 (assocLastClass K p q (ofPath2 K η)),
    fun η q r => (e3 _ _).2 (assocFirstClass K (ofPath2 K η) q r),
    fun p _ _ η r => (e3 _ _).2 (assocMiddleClass K p (ofPath2 K η) r),
    fun η θ => (e3 _ _).2 (whisker_interchange K (ofPath2 K η) (ofPath2 K θ)),
    fun p q r s => (e3 _ _).2 ((assoc K _ _ _).trans (pentagonClass K p q r s)),
    fun p q => (e3 _ _).2 (triangleClass K p q),
    fun p => ⟨K.invPath p, ⟨K.rightInversePath2 p⟩, ⟨K.leftInversePath2 p⟩⟩⟩
  · intro a b p q η i j hi hj
    obtain rfl : i = K.reflPath2 p := path2_ext hi
    obtain rfl : j = K.reflPath2 q := path2_ext hj
    exact ⟨(e3 _ _).2 (identity_comp K (ofPath2 K η)), (e3 _ _).2 (comp_identity K (ofPath2 K η)),
      (e3 _ _).2 (comp_inverse K (ofPath2 K η)), (e3 _ _).2 (inverse_comp K (ofPath2 K η))⟩
  · intro a b c p q i j hi hj
    obtain rfl : i = K.reflPath2 q := path2_ext hi
    obtain rfl : j = K.reflPath2 (K.compPath p q) := path2_ext hj
    exact (e3 _ _).2 (whiskerLeft_identity K p q)
  · intro a b c p q i j hi hj
    obtain rfl : i = K.reflPath2 p := path2_ext hi
    obtain rfl : j = K.reflPath2 (K.compPath p q) := path2_ext hj
    exact (e3 _ _).2 (whiskerRight_identity K p q)
theorem unique (K : KanComplex) :
    Nonempty (Recipe K) ∧ (∀ A B : Recipe K, A = B) ∧ ∀ (A : Recipe K) (u v : Units K A), u = v := by
  refine ⟨⟨actual K⟩, fun A B => (recipe_eq A).trans (recipe_eq B).symm, fun A u v => ?_⟩
  obtain rfl := recipe_eq A
  exact (units_eq u).trans (units_eq v).symm

end Bigroupoid
end Paper.Front

namespace Paper.Front
open HigherLambdaModel.Lambda.ExtensionalKan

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
    Equal3 K Ps Pl ↔ Equal3 K F ι := by
  obtain rfl : ι = K.reflPath2 t := path2_ext hι
  rw [e3, e3, VerticalClasses.equal_iff_path3, VerticalClasses.equal_iff_path3]
  exact NaturalCoherence.AppendixB.fixedShells_iff (K := K) (I := I) (O := O) (T := T)
    ⟨S, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩ ⟨Γ, hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2⟩
    ⟨Ys, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ ⟨Yl, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩
end Paper.Front
