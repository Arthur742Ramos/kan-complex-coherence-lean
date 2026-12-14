module

public import NaturalCoherence.CoinverseNaturality
public import AutomaticCoherence.NativeFrontSeedUnconditional

@[expose] public section


/-!
# The strict seed-forgetting section

`FrontSeedCoherentExtensionalKanComplex` extends `ExtensionalKanComplex` by two seed fields:
the inner-right pentagon front contraction (`pentagonInnerRightFrontReflPath3`, FS2) and the
mixed-whiskering comparison (`wlwrPath3`, FS1).  The repository's section of the seed-forgetting
projection, `ExtensionalKanComplex.toFrontSeedCoherentNative`, selects both seeds with
`Classical.choice` out of `Nonempty` witnesses.

This file

* proves strict naturality (`NKan.Hom.*_map`) of every recipe on the route to the native mixed
  witness `KanComplex.mixedWitness_native` and to the reduced mixed front contraction
  `KanComplex.frontSeedFS1_native`;
* defines `toFrontSeedCoherentExplicit`, a section of the seed-forgetting projection whose two
  seed fields are the explicit recipes `frontSeedFS2Explicit` and `mixedWitness_native`
  (no `Classical.choice` selects a seed);
* proves that this section is strict for maps commuting with faces, degeneracies and the chosen
  fillers: `pentagonSeed_map`, `mixedSeed_map`, packaged as `seedSection_strict`.

The generic operations are stated at arbitrary corresponding data; the mixed-specific recipes are
stated at the transported data `F.path α`, `F.path2 η`, `F.path δ`, and the two final theorems
also at arbitrary corresponding data (`mixedWitness_native_map'`, `frontSeedFS1_native_map'`).
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

namespace Hom

variable {K L : NKan} (F : Hom K L)

lemma path2_simplex {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    (F.path2 α).simplex = F.map 2 α.simplex := rfl

@[simp] lemma tetrahedron_toPath3_simplex {M : KanComplex} {a b : M.Obj}
    {p q : M.PathSpace a b} {α β : M.Path2 p q}
    (ω : M.Tetrahedron (M.reflPath2 (M.reflPath b)).toTriangle β.toTriangle α.toTriangle
      (M.reflPath2 p).toTriangle) : ω.toPath3.simplex = ω.simplex := rfl

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | exact F.path2_simplex _
    | ((with_reducible apply F.symmTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.whiskerRightTriangleFillerTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.whiskerLeftWhiskerRightMidPath2_map) <;> map_tac)
    | (simp only [tetrahedron_toPath3_simplex]; map_tac))

/-! ### Generic operations -/

section Generic

variable {a b c : K.Obj} {a' b' c' : L.Obj}

lemma tetrahedronFrontPath3_map
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ₁ γ₂ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (κ : K.Path3 γ₁ γ₂)
    (ω₁ : K.Tetrahedron γ₁.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ₂.toTriangle β.toTriangle τ2 τ3)
    {p01' : L.PathSpace a' b'} {p12' p13' : L.PathSpace b' c'} {p02' p03' : L.PathSpace a' c'}
    {γ₁' γ₂' : L.Path2 p12' p13'} {α' β' : L.Path2 p02' p03'}
    {τ2' : L.Triangle p01' p03' p13'} {τ3' : L.Triangle p01' p02' p12'}
    (κ' : L.Path3 γ₁' γ₂')
    (ω₁' : L.Tetrahedron γ₁'.toTriangle α'.toTriangle τ2' τ3')
    (ω₂' : L.Tetrahedron γ₂'.toTriangle β'.toTriangle τ2' τ3')
    (hτ3 : τ3'.simplex = F.map 2 τ3.simplex) (hκ : κ'.simplex = F.map 3 κ.simplex)
    (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex) (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) :
    (L.tetrahedronFrontPath3 κ' ω₁' ω₂').simplex =
      F.map 3 (K.tetrahedronFrontPath3 κ ω₁ ω₂).simplex := by
  dsimp only [KanComplex.tetrahedronFrontPath3]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact hκ
  · exact h₂
  · exact h₁
  · exact F.reflTriangleTetrahedron_map _ _ hτ3

lemma transCongrLeftPath3_map {p q r : K.PathSpace a b} {η₁ η₂ : K.Path2 p q}
    (Κ : K.Path3 η₁ η₂) (θ : K.Path2 q r)
    {p' q' r' : L.PathSpace a' b'} {η₁' η₂' : L.Path2 p' q'}
    (Κ' : L.Path3 η₁' η₂') (θ' : L.Path2 q' r')
    (hb : b' = F.map 0 b) (hη₁ : η₁'.simplex = F.map 2 η₁.simplex)
    (hη₂ : η₂'.simplex = F.map 2 η₂.simplex) (hΚ : Κ'.simplex = F.map 3 Κ.simplex)
    (hθ : θ'.simplex = F.map 2 θ.simplex) :
    (L.transCongrLeftPath3 Κ' θ').simplex = F.map 3 (K.transCongrLeftPath3 Κ θ).simplex := by
  unfold KanComplex.transCongrLeftPath3
  map_tac

lemma transCongrRightPath3_map {p q r : K.PathSpace a b} (η : K.Path2 p q)
    {θ₁ θ₂ : K.Path2 q r} (Κ : K.Path3 θ₁ θ₂)
    {p' q' r' : L.PathSpace a' b'} (η' : L.Path2 p' q')
    {θ₁' θ₂' : L.Path2 q' r'} (Κ' : L.Path3 θ₁' θ₂')
    (hb : b' = F.map 0 b) (hη : η'.simplex = F.map 2 η.simplex)
    (hθ₁ : θ₁'.simplex = F.map 2 θ₁.simplex) (hθ₂ : θ₂'.simplex = F.map 2 θ₂.simplex)
    (hΚ : Κ'.simplex = F.map 3 Κ.simplex) :
    (L.transCongrRightPath3 η' Κ').simplex = F.map 3 (K.transCongrRightPath3 η Κ).simplex := by
  unfold KanComplex.transCongrRightPath3
  map_tac

lemma transFromTriangleComparisonPath3_map {p q r : K.PathSpace a b}
    (α : K.Path2 p q) (β : K.Path2 p r)
    {p' q' r' : L.PathSpace a' b'} (α' : L.Path2 p' q') (β' : L.Path2 p' r')
    (hb : b' = F.map 0 b) (hα : α'.simplex = F.map 2 α.simplex)
    (hβ : β'.simplex = F.map 2 β.simplex) :
    (L.transFromTriangleComparisonPath3 α' β').simplex =
      F.map 3 (K.transFromTriangleComparisonPath3 α β).simplex := by
  unfold KanComplex.transFromTriangleComparisonPath3
  map_tac

lemma symmReflPath2BridgeTetrahedron_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.symmReflPath2BridgeTetrahedron p').simplex =
      F.map 3 (K.symmReflPath2BridgeTetrahedron p).simplex := by
  unfold KanComplex.symmReflPath2BridgeTetrahedron
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.tetrahedronFrontPath3_map) <;> map_tac)
    | ((with_reducible apply F.transCongrLeftPath3_map) <;> map_tac)
    | ((with_reducible apply F.transCongrRightPath3_map) <;> map_tac)
    | ((with_reducible apply F.transFromTriangleComparisonPath3_map) <;> map_tac)
    | ((with_reducible apply F.symmReflPath2BridgeTetrahedron_map) <;> map_tac))

lemma trianglePath2SymmAuxTetrahedron_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hc : c' = F.map 0 c) (hm : m'.simplex = F.map 1 m.simplex)
    (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    (L.trianglePath2SymmAuxTetrahedron τ₁' τ₂').simplex =
      F.map 3 (K.trianglePath2SymmAuxTetrahedron τ₁ τ₂).simplex := by
  dsimp only [KanComplex.trianglePath2SymmAuxTetrahedron]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

lemma trianglePath2TransBoundaryTetrahedron_map {p : K.PathSpace a b}
    {l m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p l q) (τ₂ : K.Triangle p m q) (τ₃ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {l' m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' l' q') (τ₂' : L.Triangle p' m' q') (τ₃' : L.Triangle p' n' q')
    (hc : c' = F.map 0 c) (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex)
    (h₃ : τ₃'.simplex = F.map 2 τ₃.simplex) :
    (L.trianglePath2TransBoundaryTetrahedron τ₁' τ₂' τ₃').simplex =
      F.map 3 (K.trianglePath2TransBoundaryTetrahedron τ₁ τ₂ τ₃).simplex := by
  dsimp only [KanComplex.trianglePath2TransBoundaryTetrahedron]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.trianglePath2SymmAuxTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.trianglePath2TransBoundaryTetrahedron_map) <;> map_tac))

lemma trianglePath2TransPath3_map {p : K.PathSpace a b}
    {l m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p l q) (τ₂ : K.Triangle p m q) (τ₃ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {l' m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' l' q') (τ₂' : L.Triangle p' m' q') (τ₃' : L.Triangle p' n' q')
    (hc : c' = F.map 0 c) (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex)
    (h₃ : τ₃'.simplex = F.map 2 τ₃.simplex) :
    (L.trianglePath2TransPath3 τ₁' τ₂' τ₃').simplex =
      F.map 3 (K.trianglePath2TransPath3 τ₁ τ₂ τ₃).simplex := by
  unfold KanComplex.trianglePath2TransPath3
  map_tac

lemma trianglePath2SymmPath3_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hc : c' = F.map 0 c) (hm : m'.simplex = F.map 1 m.simplex)
    (hn : n'.simplex = F.map 1 n.simplex) (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    (L.trianglePath2SymmPath3 τ₁' τ₂').simplex =
      F.map 3 (K.trianglePath2SymmPath3 τ₁ τ₂).simplex := by
  unfold KanComplex.trianglePath2SymmPath3
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.trianglePath2TransPath3_map) <;> map_tac)
    | ((with_reducible apply F.trianglePath2SymmPath3_map) <;> map_tac))

lemma reverseParallelTetrahedron_map {p : K.PathSpace a b}
    {l m : K.PathSpace a c} {q r : K.PathSpace b c}
    {η : K.Path2 q r} {ηinv : K.Path2 r q} {θ : K.Path2 l m}
    {τ₁ : K.Triangle p l q} {τ₂ : K.Triangle p m r}
    (κ : K.Tetrahedron η.toTriangle θ.toTriangle τ₂ τ₁)
    (σ : K.Tetrahedron (K.reflPath2 (K.reflPath c)).toTriangle ηinv.toTriangle
      (K.reflPath2 q).toTriangle η.toTriangle)
    {p' : L.PathSpace a' b'} {l' m' : L.PathSpace a' c'} {q' r' : L.PathSpace b' c'}
    {η' : L.Path2 q' r'} {ηinv' : L.Path2 r' q'} {θ' : L.Path2 l' m'}
    {τ₁' : L.Triangle p' l' q'} {τ₂' : L.Triangle p' m' r'}
    (κ' : L.Tetrahedron η'.toTriangle θ'.toTriangle τ₂' τ₁')
    (σ' : L.Tetrahedron (L.reflPath2 (L.reflPath c')).toTriangle ηinv'.toTriangle
      (L.reflPath2 q').toTriangle η'.toTriangle)
    (hc : c' = F.map 0 c) (hl : l'.simplex = F.map 1 l.simplex)
    (hθ : θ'.simplex = F.map 2 θ.simplex) (hτ₁ : τ₁'.simplex = F.map 2 τ₁.simplex)
    (hκ : κ'.simplex = F.map 3 κ.simplex) (hσ : σ'.simplex = F.map 3 σ.simplex) :
    (L.reverseParallelTetrahedron κ' σ').simplex =
      F.map 3 (K.reverseParallelTetrahedron κ σ).simplex := by
  dsimp only [KanComplex.reverseParallelTetrahedron]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.reverseParallelTetrahedron_map) <;> map_tac))

end Generic

/-! ### The mixed-whiskering route at the transported data -/

section Mixed

variable {a b c d : K.Obj}

section Front

variable (q : K.PathSpace a b) (r : K.PathSpace b c) (s : K.PathSpace c d)

lemma pentagonWhiskerFrontPath2_map :
    (L.pentagonWhiskerFrontPath2 (F.path q) (F.path r) (F.path s)).simplex =
      F.map 2 (K.pentagonWhiskerFrontPath2 q r s).simplex := by
  unfold KanComplex.pentagonWhiskerFrontPath2
  map_tac

lemma pentagonWhiskerFrontComparisonPath3_map :
    (L.pentagonWhiskerFrontComparisonPath3 (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonWhiskerFrontComparisonPath3 q r s).simplex := by
  unfold KanComplex.pentagonWhiskerFrontComparisonPath3
  apply F.tetrahedronPath3_map
  · map_tac
  · map_tac
  · map_tac
  · map_tac

lemma pentagonFrontSymmAssociatorPath3_map :
    (L.pentagonFrontSymmAssociatorPath3 (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonFrontSymmAssociatorPath3 q r s).simplex := by
  unfold KanComplex.pentagonFrontSymmAssociatorPath3
  map_tac

lemma pentagonWhiskerFrontSymmAssociatorPath3_map :
    (L.pentagonWhiskerFrontSymmAssociatorPath3 (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonWhiskerFrontSymmAssociatorPath3 q r s).simplex := by
  unfold KanComplex.pentagonWhiskerFrontSymmAssociatorPath3
  apply F.transPath3_map
  · map_tac
  · map_tac
  · exact F.pentagonWhiskerFrontComparisonPath3_map q r s
  · exact F.pentagonFrontSymmAssociatorPath3_map q r s

end Front

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.pentagonWhiskerFrontPath2_map _ _ _
    | with_reducible exact F.pentagonWhiskerFrontComparisonPath3_map _ _ _
    | with_reducible exact F.pentagonFrontSymmAssociatorPath3_map _ _ _
    | with_reducible exact F.pentagonWhiskerFrontSymmAssociatorPath3_map _ _ _)

section Whisker

variable (α : K.PathSpace a b) {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d)

lemma whiskerLeftWhiskerRightMidFillerTetrahedron_map :
    (L.whiskerLeftWhiskerRightMidFillerTetrahedron (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidFillerTetrahedron α η δ).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightMidFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftWhiskerRightMidHorn]
  split_ifs <;> map_tac

lemma whiskerLeftWhiskerRightMidFillerTetrahedronExact_map :
    (L.whiskerLeftWhiskerRightMidFillerTetrahedronExact (F.path α) (F.path2 η)
      (F.path δ)).simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidFillerTetrahedronExact α η δ).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightMidFillerTetrahedronExact]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftWhiskerRightMidHornExact]
  split_ifs <;> map_tac

lemma whiskerLeftWhiskerRightMidPath2_mapPath :
    (L.whiskerLeftWhiskerRightMidPath2 (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 2 (K.whiskerLeftWhiskerRightMidPath2 α η δ).simplex :=
  F.whiskerLeftWhiskerRightMidPath2_map α η δ _ _ _ rfl rfl rfl rfl rfl rfl

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.whiskerLeftWhiskerRightMidFillerTetrahedron_map _ _ _
    | with_reducible exact F.whiskerLeftWhiskerRightMidFillerTetrahedronExact_map _ _ _
    | with_reducible exact F.whiskerLeftWhiskerRightMidPath2_mapPath _ _ _)

lemma whiskerLeftWhiskerRightMidLeftComparisonTetrahedron_map :
    (L.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron (F.path α) (F.path2 η)
      (F.path δ)).simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron α η δ).simplex := by
  unfold KanComplex.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron
  map_tac

lemma whiskerLeftWhiskerRightMidLeftPath3_map :
    (L.whiskerLeftWhiskerRightMidLeftPath3 (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidLeftPath3 α η δ).simplex := by
  unfold KanComplex.whiskerLeftWhiskerRightMidLeftPath3
  apply F.tetrahedronPath3_map
  · map_tac
  · map_tac
  · map_tac
  · exact F.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron_map α η δ

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron_map _ _ _
    | with_reducible exact F.whiskerLeftWhiskerRightMidLeftPath3_map _ _ _)

/-- The midpoint/right comparison type, at `K`. -/
abbrev MidRight (K : NKan) {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :=
  K.Path3
    (K.trianglePath2 (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
    (K.symmPath2 (K.associatorPath2 α γ δ))

/-- The midpoint/front comparison type, at `K`. -/
abbrev MidFront (K : NKan) {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :=
  K.Path3
    (K.trianglePath2 (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
    (K.pentagonWhiskerFrontPath2 α γ δ)

/-- The reduced triangle comparison type, at `K`. -/
abbrev TriComparison (K : NKan) {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :=
  K.Path3
    (K.trianglePath2 (K.associatorPath2 α β δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
    (K.transPath2 (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ))
      (K.symmPath2 (K.associatorPath2 α γ δ)))

/-- The normalized mixed boundary tetrahedron type, at `K`. -/
abbrev MixedBoundary (K : NKan) {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :=
  K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
    (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
    (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
    (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle

variable {α η δ}

lemma whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison_map
    (h : MidRight K α η δ) (h' : MidRight L (F.path α) (F.path2 η) (F.path δ))
    (hh : h'.simplex = F.map 3 h.simplex) :
    (L.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison _ _ _ h').simplex =
      F.map 3
        (K.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison α η δ
          h).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison]
  map_tac

lemma whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront_map
    (h : MidFront K α η δ) (h' : MidFront L (F.path α) (F.path2 η) (F.path δ))
    (hh : h'.simplex = F.map 3 h.simplex) :
    (L.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront _ _ _ h').simplex =
      F.map 3
        (K.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront α η δ h).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront]
  apply F.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison_map
  map_tac

lemma whiskerLeftWhiskerRightPath3FromTriangleComparison_map
    (h : TriComparison K α η δ) (h' : TriComparison L (F.path α) (F.path2 η) (F.path δ))
    (hh : h'.simplex = F.map 3 h.simplex) :
    (L.whiskerLeftWhiskerRightPath3FromTriangleComparison _ _ _ h').simplex =
      F.map 3 (K.whiskerLeftWhiskerRightPath3FromTriangleComparison α η δ h).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightPath3FromTriangleComparison]
  map_tac

lemma whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron_map
    (Ω : MixedBoundary K α η δ) (Ω' : MixedBoundary L (F.path α) (F.path2 η) (F.path δ))
    (hΩ : Ω'.simplex = F.map 3 Ω.simplex) :
    (L.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron _ _ _ Ω').simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron α η δ Ω).simplex := by
  unfold KanComplex.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible
        apply F.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison_map) <;>
          map_tac)
    | ((with_reducible
        apply F.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront_map) <;>
          map_tac)
    | ((with_reducible apply F.whiskerLeftWhiskerRightPath3FromTriangleComparison_map) <;>
          map_tac)
    | ((with_reducible apply F.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron_map) <;>
          map_tac))

variable (α η δ)

lemma mixedTransportFirst_map :
    (L.mixedTransportFirst (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.mixedTransportFirst α η δ).simplex := by
  dsimp only [KanComplex.mixedTransportFirst, fillFourMixed]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.mixedTransportFirst_map _ _ _)

lemma mixedTransportSecond_map :
    (L.mixedTransportSecond (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.mixedTransportSecond α η δ).simplex := by
  dsimp only [KanComplex.mixedTransportSecond, fillFourMixed]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.mixedTransportSecond_map _ _ _)

lemma mixedTransportThird_map :
    (L.mixedTransportThird (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.mixedTransportThird α η δ).simplex := by
  dsimp only [KanComplex.mixedTransportThird, fillFourMixed]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.mixedTransportThird_map _ _ _)

/-- Strict naturality of the native normalized mixed boundary tetrahedron. -/
lemma mixedNormalizedBoundary_native_map :
    (L.mixedNormalizedBoundary_native (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.mixedNormalizedBoundary_native α η δ).simplex := by
  unfold KanComplex.mixedNormalizedBoundary_native
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic|
      with_reducible exact F.mixedNormalizedBoundary_native_map _ _ _)

/-- **Strict naturality of the native mixed-whiskering witness** (the `wlwrPath3` seed). -/
theorem mixedWitness_native_map :
    (L.mixedWitness_native (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.mixedWitness_native α η δ).simplex := by
  unfold KanComplex.mixedWitness_native
  map_tac

lemma whiskerLeftWhiskerRightMidRightSimplex_map :
    L.whiskerLeftWhiskerRightMidRightSimplex (F.path α) (F.path2 η) (F.path δ) =
      F.map 3 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ) := by
  unfold KanComplex.whiskerLeftWhiskerRightMidRightSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftWhiskerRightMidRightHorn]
  split_ifs <;> map_tac

lemma whiskerLeftWhiskerRightMidRightFrontPath2_map :
    (L.whiskerLeftWhiskerRightMidRightFrontPath2 (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 2 (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightMidRightFrontPath2]
  rw [F.map_face 2 0 _ (by omega), F.whiskerLeftWhiskerRightMidRightSimplex_map]

lemma whiskerLeftWhiskerRightMidRightCandidateTetrahedron_map :
    (L.whiskerLeftWhiskerRightMidRightCandidateTetrahedron (F.path α) (F.path2 η)
      (F.path δ)).simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidRightCandidateTetrahedron α η δ).simplex :=
  F.whiskerLeftWhiskerRightMidRightSimplex_map α η δ

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.whiskerLeftWhiskerRightMidRightFrontPath2_map _ _ _
    | with_reducible exact F.whiskerLeftWhiskerRightMidRightCandidateTetrahedron_map _ _ _)

variable {α η δ}

lemma whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3_map
    (h : MidRight K α η δ) (h' : MidRight L (F.path α) (F.path2 η) (F.path δ))
    (hh : h'.simplex = F.map 3 h.simplex) :
    (L.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3 _ _ _ h').simplex =
      F.map 3 (K.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3 α η δ h).simplex := by
  unfold KanComplex.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3
  map_tac

variable (α η δ)

/-- **Strict naturality of the reduced mixed front contraction** `frontSeedFS1_native`. -/
theorem frontSeedFS1_native_map :
    (L.frontSeedFS1_native (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 (K.frontSeedFS1_native α η δ).simplex := by
  unfold KanComplex.frontSeedFS1_native
  apply F.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3_map
  map_tac

end Whisker

/-! ### The two mixed seeds at arbitrary corresponding data -/

section Arbitrary

variable {a' b' c' d' : L.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c} (η : K.Path2 β γ)
  (δ : K.PathSpace c d) (α' : L.PathSpace a' b') {β' γ' : L.PathSpace b' c'}
  (η' : L.Path2 β' γ') (δ' : L.PathSpace c' d')

include F in
private lemma mixed_data_eq (hα : α'.simplex = F.map 1 α.simplex)
    (hβ : β'.simplex = F.map 1 β.simplex) (hγ : γ'.simplex = F.map 1 γ.simplex)
    (hη : η'.simplex = F.map 2 η.simplex) (hδ : δ'.simplex = F.map 1 δ.simplex)
    (P : ∀ {a' b' c' d' : L.Obj} (_ : L.PathSpace a' b') {β' γ' : L.PathSpace b' c'}
      (_ : L.Path2 β' γ') (_ : L.PathSpace c' d'), Prop)
    (h : P (F.path α) (F.path2 η) (F.path δ)) : P α' η' δ' := by
  have ha : a' = F.obj a :=
    α'.source.symm.trans (by rw [hα, ← F.map_face 0 1 _ (by omega), α.source])
  have hb : b' = F.obj b :=
    α'.target.symm.trans (by rw [hα, ← F.map_face 0 0 _ (by omega), α.target])
  have hc : c' = F.obj c :=
    δ'.source.symm.trans (by rw [hδ, ← F.map_face 0 1 _ (by omega), δ.source])
  have hd : d' = F.obj d :=
    δ'.target.symm.trans (by rw [hδ, ← F.map_face 0 0 _ (by omega), δ.target])
  subst ha hb hc hd
  obtain rfl : α' = F.path α := pathSpace_ext hα
  obtain rfl : β' = F.path β := pathSpace_ext hβ
  obtain rfl : γ' = F.path γ := pathSpace_ext hγ
  obtain rfl : δ' = F.path δ := pathSpace_ext hδ
  obtain rfl : η' = F.path2 η := path2_ext hη
  exact h

/-- Strict naturality of the native mixed witness at arbitrary target data whose simplices are
the images of the source data. -/
theorem mixedWitness_native_map' (hα : α'.simplex = F.map 1 α.simplex)
    (hβ : β'.simplex = F.map 1 β.simplex) (hγ : γ'.simplex = F.map 1 γ.simplex)
    (hη : η'.simplex = F.map 2 η.simplex) (hδ : δ'.simplex = F.map 1 δ.simplex) :
    (L.mixedWitness_native α' η' δ').simplex = F.map 3 (K.mixedWitness_native α η δ).simplex :=
  F.mixed_data_eq α η δ α' η' δ' hα hβ hγ hη hδ
    (fun α' _ _ η' δ' =>
      (L.mixedWitness_native α' η' δ').simplex = F.map 3 (K.mixedWitness_native α η δ).simplex)
    (F.mixedWitness_native_map α η δ)

/-- Strict naturality of the reduced mixed front contraction at arbitrary target data whose
simplices are the images of the source data. -/
theorem frontSeedFS1_native_map' (hα : α'.simplex = F.map 1 α.simplex)
    (hβ : β'.simplex = F.map 1 β.simplex) (hγ : γ'.simplex = F.map 1 γ.simplex)
    (hη : η'.simplex = F.map 2 η.simplex) (hδ : δ'.simplex = F.map 1 δ.simplex) :
    (L.frontSeedFS1_native α' η' δ').simplex = F.map 3 (K.frontSeedFS1_native α η δ).simplex :=
  F.mixed_data_eq α η δ α' η' δ' hα hβ hγ hη hδ
    (fun α' _ _ η' δ' =>
      (L.frontSeedFS1_native α' η' δ').simplex = F.map 3 (K.frontSeedFS1_native α η δ).simplex)
    (F.frontSeedFS1_native_map α η δ)

end Arbitrary

end Mixed

end Hom

end NKan

/-! ### The choice-free section and its strictness -/

/-- **The explicit seed section.** Every extensional Kan complex carries the two front seeds,
given by fixed recipes in its chosen fillers: the pentagon seed is `frontSeedFS2Explicit` and the
mixed seed is `KanComplex.mixedWitness_native`. No seed is selected by `Classical.choice`
(compare `ExtensionalKanComplex.toFrontSeedCoherentNative`). -/
noncomputable def toFrontSeedCoherentExplicit (M : ExtensionalKanComplex) :
    FrontSeedCoherentExtensionalKanComplex where
  toExtensionalKanComplex := M
  pentagonInnerRightFrontReflPath3 := fun p q r s =>
    NKan.frontSeedFS2Explicit M.toReflexiveKanComplex.toKanComplex p q r s
  wlwrPath3 := fun {_ _ _ _} α {_ _} η δ =>
    M.toReflexiveKanComplex.toKanComplex.mixedWitness_native α η δ

/-- The explicit section is a section of the seed-forgetting projection, definitionally. -/
@[simp] theorem toFrontSeedCoherentExplicit_forget (M : ExtensionalKanComplex) :
    (toFrontSeedCoherentExplicit M).toExtensionalKanComplex = M := rfl

/-- The pentagon seed of the explicit section is the explicit front-refl recipe. -/
theorem toFrontSeedCoherentExplicit_pentagonSeed (M : ExtensionalKanComplex)
    {a b c d e : M.toReflexiveKanComplex.Obj} (p : M.toReflexiveKanComplex.PathSpace a b)
    (q : M.toReflexiveKanComplex.PathSpace b c) (r : M.toReflexiveKanComplex.PathSpace c d)
    (s : M.toReflexiveKanComplex.PathSpace d e) :
    (toFrontSeedCoherentExplicit M).pentagonInnerRightFrontReflPath3 p q r s =
      NKan.frontSeedFS2Explicit M.toReflexiveKanComplex.toKanComplex p q r s := rfl

/-- The mixed seed of the explicit section is the native mixed witness. -/
theorem toFrontSeedCoherentExplicit_mixedSeed (M : ExtensionalKanComplex)
    {a b c d : M.toReflexiveKanComplex.Obj} (α : M.toReflexiveKanComplex.PathSpace a b)
    {β γ : M.toReflexiveKanComplex.PathSpace b c} (η : M.toReflexiveKanComplex.Path2 β γ)
    (δ : M.toReflexiveKanComplex.PathSpace c d) :
    (toFrontSeedCoherentExplicit M).wlwrPath3 α η δ =
      M.toReflexiveKanComplex.toKanComplex.mixedWitness_native α η δ := rfl

section Strict

variable {M N : ExtensionalKanComplex}
  (F : NKan.Hom M.toReflexiveKanComplex.toKanComplex N.toReflexiveKanComplex.toKanComplex)

/-- **Strictness of the section, pentagon seed.** A map of the underlying native Kan complexes
commuting with faces, degeneracies and the chosen fillers carries the pentagon seed of the
explicit section of `M` to the pentagon seed of the explicit section of `N` at the image data. -/
theorem pentagonSeed_map {a b c d e : M.toReflexiveKanComplex.Obj}
    (p : M.toReflexiveKanComplex.PathSpace a b) (q : M.toReflexiveKanComplex.PathSpace b c)
    (r : M.toReflexiveKanComplex.PathSpace c d) (s : M.toReflexiveKanComplex.PathSpace d e) :
    ((toFrontSeedCoherentExplicit N).pentagonInnerRightFrontReflPath3
        (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 ((toFrontSeedCoherentExplicit M).pentagonInnerRightFrontReflPath3 p q r s).simplex :=
  F.frontSeedFS2Explicit_map p q r s

/-- **Strictness of the section, mixed seed.** -/
theorem mixedSeed_map {a b c d : M.toReflexiveKanComplex.Obj}
    (α : M.toReflexiveKanComplex.PathSpace a b) {β γ : M.toReflexiveKanComplex.PathSpace b c}
    (η : M.toReflexiveKanComplex.Path2 β γ) (δ : M.toReflexiveKanComplex.PathSpace c d) :
    ((toFrontSeedCoherentExplicit N).wlwrPath3 (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 ((toFrontSeedCoherentExplicit M).wlwrPath3 α η δ).simplex :=
  F.mixedWitness_native_map α η δ

/-- A map of the underlying native Kan complexes is a strict map of the explicit seed sections
when it carries both seeds of the source to the seeds of the target at the image data. -/
structure SeedSectionStrict (M N : ExtensionalKanComplex)
    (F : NKan.Hom M.toReflexiveKanComplex.toKanComplex N.toReflexiveKanComplex.toKanComplex) :
    Prop where
  pentagon : ∀ {a b c d e : M.toReflexiveKanComplex.Obj}
    (p : M.toReflexiveKanComplex.PathSpace a b) (q : M.toReflexiveKanComplex.PathSpace b c)
    (r : M.toReflexiveKanComplex.PathSpace c d) (s : M.toReflexiveKanComplex.PathSpace d e),
    ((toFrontSeedCoherentExplicit N).pentagonInnerRightFrontReflPath3
        (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 ((toFrontSeedCoherentExplicit M).pentagonInnerRightFrontReflPath3 p q r s).simplex
  mixed : ∀ {a b c d : M.toReflexiveKanComplex.Obj}
    (α : M.toReflexiveKanComplex.PathSpace a b) {β γ : M.toReflexiveKanComplex.PathSpace b c}
    (η : M.toReflexiveKanComplex.Path2 β γ) (δ : M.toReflexiveKanComplex.PathSpace c d),
    ((toFrontSeedCoherentExplicit N).wlwrPath3 (F.path α) (F.path2 η) (F.path δ)).simplex =
      F.map 3 ((toFrontSeedCoherentExplicit M).wlwrPath3 α η δ).simplex
  forget_source : (toFrontSeedCoherentExplicit M).toExtensionalKanComplex = M
  forget_target : (toFrontSeedCoherentExplicit N).toExtensionalKanComplex = N

/-- **The explicit seed section is strict**: every map commuting with faces, degeneracies and the
chosen fillers preserves both seeds on the nose, and forgetting the seeds returns the input. -/
theorem seedSection_strict : SeedSectionStrict M N F where
  pentagon := pentagonSeed_map F
  mixed := mixedSeed_map F
  forget_source := rfl
  forget_target := rfl

end Strict

end NaturalCoherence

#print axioms NaturalCoherence.seedSection_strict
#print axioms NaturalCoherence.toFrontSeedCoherentExplicit
#print axioms NaturalCoherence.NKan.Hom.frontSeedFS1_native_map'
#print axioms NaturalCoherence.NKan.Hom.mixedWitness_native_map'
