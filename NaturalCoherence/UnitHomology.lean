module

public import NaturalCoherence.AnodyneHomology
public import NaturalCoherence.GeometricExamples
public import AutomaticCoherence.MainTheorem

@[expose] public section


/-!
# The realization unit `X ⟶ Sing |X|` is a homology isomorphism for every simplicial set

`AutomaticCoherence/MainTheorem.lean` proves that the unit `η_X : X ⟶ Sing |X|` of Mathlib's adjunction `sSetTopAdj` is
a simplicial homotopy equivalence when `X` is a Kan complex. Here the Kan hypothesis is removed
at the level of simplicial homology:

* **`isIso_homologyMap_unit`**: for *every* simplicial set `X`, `H_d(η_X; R)` is an isomorphism,
  for every `d` and coefficients `R` in an abelian category with exact coproducts and exact
  filtered colimits (the hypotheses of `AnodyneHomology.isIso_homologyMap_of_anodyne`).

So the simplicial homology of `X` is the singular homology of `|X|` (the homological form of
Milnor's theorem). No topology is used beyond "singular complexes are Kan".

Proof. Let `j : X ⟶ R` be an anodyne extension to a Kan complex (small object argument).
1. `Sing |X|` is Kan, so `η_X` extends along `j` to `ρ : R ⟶ Sing |X|`, `j ≫ ρ = η_X`. Let
   `r : |R| ⟶ |X|` be its adjoint; then `|j| ≫ r = 𝟙`, so `Sing |j| ≫ Sing r = 𝟙` and
   `H(Sing |j|)` is a split monomorphism.
2. `ρ ≫ Sing |j|` and `η_R` agree after `j` (naturality of `η`). Since `H(j)` is an isomorphism
   (`isIso_homologyMap_of_anodyne`), `H(ρ) ≫ H(Sing |j|) = H(η_R)`, which is an isomorphism by the
   Kan case. So `H(Sing |j|)` is also a split epimorphism, hence an isomorphism, and then so is
   `H(ρ)`.
3. `H(η_X) = H(j) ≫ H(ρ)`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe w u

namespace NaturalCoherence.UnitHomology

open SSet AnodyneHomology modelCategoryQuillen Geometric

/-- For a Kan complex `X`, the realization unit `X ⟶ Sing |X|` induces isomorphisms on simplicial
homology with any coefficients (homotopy invariance and `realizationUnit_isHomotopyEquivalence`). -/
theorem isIso_homologyMap_unit_of_kan {D : Type*} [Category D] [Preadditive D]
    [HasCoproducts.{w} D] [CategoryWithHomology D] (X : SSet.{w}) [KanComplex X] (R : D)
    (d : ℕ) : IsIso (SSet.homologyMap (sSetTopAdj.unit.app X) R d) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence X
  exact ⟨⟨SSet.homologyMap g R d, by
    rw [← SSet.homologyMap_comp, h₁.congr_homologyMap]; exact SSet.homologyMap_id .., by
    rw [← SSet.homologyMap_comp, h₂.congr_homologyMap]; exact SSet.homologyMap_id ..⟩⟩

section Replacement

variable (X : SSet.{w})

/-- A fibrant replacement of `X`, from the small object argument for horn inclusions. -/
noncomputable abbrev replData :=
  MorphismProperty.factorizationData (J.{w}.rlp.llp) (J.{w}.rlp) (terminal.from X)

/-- The fibrant replacement `R X`. -/
noncomputable abbrev repl : SSet.{w} := (replData X).Z

/-- The anodyne extension `X ⟶ R X`. -/
noncomputable abbrev replι : X ⟶ repl X := (replData X).i

lemma anodyneExtensions_replι : anodyneExtensions (replι X) := (replData X).hi

instance kanComplex_repl : KanComplex (repl X) := by
  rw [KanComplex, isFibrant_iff, fibration_iff]
  have h := (replData X).hp
  rwa [Subsingleton.elim (replData X).p (terminal.from _)] at h

/-- Every map from `X` to a Kan complex extends along an anodyne extension. -/
theorem exists_extension {X Y Z : SSet.{w}} (j : X ⟶ Y) (hj : anodyneExtensions j)
    [KanComplex Z] (f : X ⟶ Z) : ∃ φ : Y ⟶ Z, j ≫ φ = f := by
  have hfib : fibrations SSet.{w} (terminal.from Z) := by
    have : IsFibrant Z := (inferInstance : KanComplex Z)
    rw [isFibrant_iff] at this
    exact mem_fibrations _
  have := hj _ hfib
  have sq : CommSq f j (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end Replacement

section Unit

variable {C : Type u} [Category.{w} C] [Abelian C] [HasCoproducts.{w} C] [AB4OfSize.{w} C]
  [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C] (R : C)

/-- **The realization unit of an arbitrary simplicial set is a homology isomorphism.** For every
simplicial set `X` (no Kan condition), `H_d(X; R) ⟶ H_d(Sing |X|; R)` is an isomorphism. -/
theorem isIso_homologyMap_unit (X : SSet.{w}) (d : ℕ) :
    IsIso (SSet.homologyMap (sSetTopAdj.unit.app X) R d) := by
  have hj : IsIso (SSet.homologyMap (replι X) R d) :=
    isIso_homologyMap_of_anodyne R _ (anodyneExtensions_replι X) d
  have hK : KanComplex (TopCat.toSSet.obj (SSet.toTop.obj X)) := inferInstance
  obtain ⟨ρ, hρ⟩ : ∃ ρ : repl X ⟶ TopCat.toSSet.obj (SSet.toTop.obj X),
      replι X ≫ ρ = sSetTopAdj.unit.app X :=
    exists_extension (Z := TopCat.toSSet.obj (SSet.toTop.obj X)) (replι X)
      (anodyneExtensions_replι X) (sSetTopAdj.unit.app X)
  -- the adjoint retraction `r : |R X| ⟶ |X|`
  let r : SSet.toTop.obj (repl X) ⟶ SSet.toTop.obj X := (sSetTopAdj.homEquiv _ _).symm ρ
  have hr : SSet.toTop.map (replι X) ≫ r = 𝟙 _ := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [sSetTopAdj.homEquiv_naturality_left, Equiv.apply_symm_apply, hρ,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  let S := TopCat.toSSet.map (SSet.toTop.map (replι X))
  have hmono : SSet.homologyMap S R d ≫ SSet.homologyMap (TopCat.toSSet.map r) R d = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
    exact SSet.homologyMap_id ..
  have hunit : IsIso (SSet.homologyMap (sSetTopAdj.unit.app (repl X)) R d) :=
    isIso_homologyMap_unit_of_kan (repl X) R d
  have hcomp : SSet.homologyMap ρ R d ≫ SSet.homologyMap S R d =
      SSet.homologyMap (sSetTopAdj.unit.app (repl X)) R d := by
    rw [← cancel_epi (SSet.homologyMap (replι X) R d), ← SSet.homologyMap_comp,
      ← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Category.assoc, hρ]
    congr 1
    exact (sSetTopAdj.unit.naturality (replι X)).symm
  -- `H(S)` is a split epimorphism and a split monomorphism
  have hS : IsIso (SSet.homologyMap S R d) := by
    have hepi : IsSplitEpi (SSet.homologyMap S R d) :=
      ⟨⟨⟨inv (SSet.homologyMap (sSetTopAdj.unit.app (repl X)) R d) ≫ SSet.homologyMap ρ R d, by
        rw [Category.assoc, hcomp, IsIso.inv_hom_id]⟩⟩⟩
    have hm : IsSplitMono (SSet.homologyMap S R d) := ⟨⟨⟨_, hmono⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  have hρ' : IsIso (SSet.homologyMap ρ R d) := by
    have : IsIso (SSet.homologyMap ρ R d ≫ SSet.homologyMap S R d) := hcomp ▸ hunit
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap S R d)
  rw [← hρ, SSet.homologyMap_comp]
  infer_instance

/-- The comparison isomorphism `H_d(X; R) ≅ H_d(Sing |X|; R)`. -/
noncomputable def unitHomologyIso (X : SSet.{w}) (d : ℕ) :
    X.homology R d ≅ (TopCat.toSSet.obj (SSet.toTop.obj X)).homology R d :=
  haveI := isIso_homologyMap_unit R X d
  asIso (SSet.homologyMap (sSetTopAdj.unit.app X) R d)

/-- If `ψ : |X| ⟶ T` is an isomorphism of spaces (a homeomorphism), its adjoint `X ⟶ Sing T` is a
homology isomorphism. -/
theorem isIso_homologyMap_adjoint (X : SSet.{w}) (T : TopCat.{w}) (ψ : SSet.toTop.obj X ⟶ T)
    [IsIso ψ] (d : ℕ) : IsIso (SSet.homologyMap (sSetTopAdj.homEquiv _ _ ψ) R d) := by
  have := isIso_homologyMap_unit R X d
  rw [Adjunction.homEquiv_unit, SSet.homologyMap_comp]
  have : IsIso (SSet.homologyMap (TopCat.toSSet.map ψ) R d) :=
    ⟨⟨SSet.homologyMap (TopCat.toSSet.map (inv ψ)) R d, by
      rw [← SSet.homologyMap_comp, ← Functor.map_comp, IsIso.hom_inv_id]
      rw [CategoryTheory.Functor.map_id]
      exact SSet.homologyMap_id .., by
      rw [← SSet.homologyMap_comp, ← Functor.map_comp, IsIso.inv_hom_id]
      rw [CategoryTheory.Functor.map_id]
      exact SSet.homologyMap_id ..⟩⟩
  infer_instance

end Unit

end NaturalCoherence.UnitHomology
