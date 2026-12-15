# Chosen-horn coherence for Kan complexes with chosen fillers

A Lean 4 / Mathlib formalization with **five Comparator targets**. `Challenge.lean` imports only
Mathlib and states the five theorems with readable definitions. `Solution.lean` proves them.
`comparator.json` selects exactly these five names and permits only the axioms `propext`,
`Quot.sound` and `Classical.choice`.

- Toolchain: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 9 packages are pinned in `lake-manifest.json`.
- Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy de Queiroz.
- Maintainer: Arthur Freitas Ramos.
- License: MIT (`LICENSE`). One file is adapted from earlier Mathlib under Apache 2.0, as stated in its
  header (`AutomaticCoherence/Compat/NNSimplex.lean`).

## The selected claim

Fix a Kan complex `K` together with a chosen filler for every horn. Define composition of paths,
inverse and vertical composition of 2-cells, the two whiskerings and the associator to be the
chosen fillers (or a face of the chosen filler) of specific, explicitly ordered horns. Then:

1. **These equations determine the operations** (`Paper.Front.unique`). For every `K` a `Recipe K`
   satisfying them exists, and any two are equal. For a recipe, the unitor equations of `Units`
   also determine the unitors.
2. **The operations form a bigroupoid up to `Equal3`** (`Paper.Front.bigroupoid`). Unitors exist, and
   for every choice of unitors all bicategory axioms hold up to `Equal3`: the pentagon, the triangle
   identity, interchange, naturality of the unitors and associator, and functoriality of whiskering.
   2-cells are invertible by the chosen inverse, and every edge is invertible up to 2-cells.
3. **Two coherence identifications have explicit witness 3-simplices that strict maps preserve on
   the nose** (`Paper.Front.witnesses`). For every `K`, explicit 3-simplices display the
   mixed-whiskering square and the pentagon front face by their faces. Every `Strict` map (one that
   sends chosen fillers to chosen fillers) sends these 3-simplices to the corresponding 3-simplices.
4. **Fixed-shell comparison** (`Paper.Front.shells`). Suppose four tetrahedra `S, Γ, Y_s, Y_l` have
   the displayed ordered faces. Then `Equal3 Ps Pl ↔ Equal3 F ι`, where `ι.simplex = ρ_t`. The
   hypotheses are face equations only; the shells need not be chosen fillers.
5. **Why naturality is only claimed for strict maps** (`Paper.horns`). This uses Mathlib's
   `SSet.KanComplex`. A horn inclusion `Λ[n+1,i] ⟶ Δ[n+1]` has a filler that is natural under
   *every* map of Kan complexes (`Paper.Extends`) **iff `n = 0`**.

### The setting, precisely

The coherence targets 1–4 use a *native* Kan complex `K`, with the following data:

- face and degeneracy functions on `Nat`-indexed simplices;
- a filler function `K.fill` for every horn `Horn K n missing` (`missing ≤ n + 1`, all `n ≥ 0`);
- the specification `fill_spec`.

A native horn supplies a facet for **every** index `i ≠ missing`. This includes indices `i > n + 1`,
on which no compatibility condition is imposed. These are the *extra indices*. The chosen filler
may depend on them, and `Takes` and `Row` specify these extra facets as well. Paths are 1-simplices
with fixed endpoints (`PathSpace`). 2-cells `Path2 p q` are 2-simplices with faces `p`, `q` and the
degenerate edge.

`Equal3 η θ` means that a single 3-simplex has faces `(ε_b, θ, η, ρ_p)` in this order. Here
`ε_b = s₁s₀b` and `ρ_p = s₁p`.

### Three notions that are kept apart

- **Chosen fillers** are data (`KanComplex.fill`). A recipe is pinned down by equations on chosen
  fillers, not by the mere existence of fillers. `unique` concerns only the specified ordered horns.
  Other horn orders or other choices of missing index are not covered.
- **Equality of 2-cell classes** is `Equal3`. The bigroupoid laws are *not* equalities of simplices.
  Each law is an identification by one 3-simplex with degenerate outer faces. `bigroupoid` and
  `shells` are statements about these classes.
- **Natural filler assertions** come in two strengths:
  - Naturality *for strict maps* is asserted on the nose, for the explicit witness 3-simplices
    (`witnesses`).
  - Naturality *under every map of Kan complexes* is impossible for horns in dimension ≥ 2
    (`horns`). `witnesses` makes no claim of that kind.

## Background and relation to Nikolaus's algebraic Kan complexes

Kan complexes with chosen fillers and filler-preserving maps are not new. The selected claim does
not depend on any novelty of the definitions.

- T. Nikolaus, *Algebraic models for higher categories*, Indag. Math. (N.S.) **21** (2011), no. 1–2,
  52–75, doi:10.1016/j.indag.2010.12.004, arXiv:1003.1342.
  - **Definition 3.1** defines an *algebraic Kan complex* as a simplicial set "together with a
    distinguished filler for each horn". It defines a map of algebraic Kan complexes as "a map that
    sends distinguished fillers to distinguished fillers". The horns are
    `Λ^k(n) → Δ(n)` with `n ≥ 1` and `0 ≤ k ≤ n` (§3.1).
  - **Free construction.** Theorem 3.2(1) states that the forgetful functor `U_A : AlgKan → sSet`
    has a left adjoint `F_A`, "constructed by iteratively attaching n-simplices as fillers for all
    horns". The construction is the iterated pushout `X → X₁ → X₂ → ⋯ → X∞` of §2.1, an instance of
    Garner's improved small object argument. Proposition 2.2 states that the unit `X → X∞` is a
    trivial cofibration, in particular a weak equivalence.
  - **Model structure.** Theorem 3.2(4–5) gives a combinatorial model structure on `AlgKan`, Quillen
    equivalent to `sSet`. §3.1 motivates fixing fillers in order to obtain fixed compositions and
    inverses.

**How this repository relates to that background:**

- **The native structure.** A native `KanComplex` is a presentation of Nikolaus's algebraic Kan
  complex with `Nat`-indexed faces. It differs in one respect: it adds the extra-index facets
  described above. A native `Strict` map is the corresponding notion of a map preserving
  distinguished fillers, for matched horns including their extra facets.
- **The free construction is background.** The repository also contains a Lean construction of the
  free chosen-filler structure on a Mathlib simplicial set (`Paper.Choice`, `Paper.Universal`,
  `Paper.chosen` in `SideResults.lean`). It is a formalization of Nikolaus's free algebraic Kan
  complex: unit monic and anodyne, unique strict extension. **No novelty is claimed for it.**
- **Two library additions, not selected.** The library proves two further things on top of the free
  construction. Neither is a Comparator target or a claim of this submission.
  - *Parameterized boundary-family representation* (`Represents`, `Parametric`). Operations natural
    for strict maps are represented by simplices of the free structure. For each boundary
    `b : ∂Δ[n] ⟶ F.X`, the strictly natural boundary families with parameter `Δ[m]` correspond
    naturally to `m`-simplices of the boundary fiber `Fiber b`.
  - *Extra-index construction* (`DecoratedFill`, `FreeExtras`, `Paper.decorated`). Fillers may read
    the unused native face indices. Free decorated structures exist, and decorations can change
    fillers.
- **Why `Paper.chosen` is not selected.**
  - Its universal property is Nikolaus's theorem.
  - The representation statements are formal consequences of freeness.
  - The boundary obstruction statements are standard homotopy theory of a Kan complex weakly
    equivalent to `A`.
  - Its exact added content is therefore not strong enough to be a selected claim.
- **The bigroupoid itself.** We do not claim that it is new that a Kan complex carries a bigroupoid
  structure up to homotopy, nor that chosen fillers fix compositions. What is checked here is:
  - the exact chosen-horn formulas for every operation, and their uniqueness;
  - the bigroupoid laws for exactly those operations, up to the stated `Equal3` identification;
  - the explicit witness 3-simplices that strict maps preserve.

## The five targets grouped by role

All five targets are stated in `Challenge.lean` and proved in `Solution.lean`.

| Role | Target | Hypotheses |
|---|---|---|
| Chosen-horn operations are determined | `Paper.Front.unique` | Any native `K`. |
| Coherence up to `Equal3` | `Paper.Front.bigroupoid` | Any native `K` and any `A : Recipe K` (unique by `unique`); then for every `u : Units K A`. |
| Strict witness formulas | `Paper.Front.witnesses` | None (existential over a recipe family `R` and witness families `M`, `P`). Preservation is for `Strict` maps only. By `unique`, `R K` is the recipe of `K`. |
| Comparison lemma for `Equal3` | `Paper.Front.shells` | Four ordered `Faces` hypotheses and `ι.simplex = ρ_t`. |
| Scope of naturality | `Paper.horns` | Mathlib simplicial sets, any `n` and `i`. |

## What is not claimed

This release does **not** formalize the whole of the authors' unpublished manuscript. It claims only
the five statements above. The `R..` labels in docstrings refer to the authors' internal obligation
map.

**Former targets, now kept as library results.** The base commit `8c2b34d` had 27 Comparator
targets. Twenty-three of them are not targets of this submission. Their statements and proofs are
unchanged and are still built by `lake build`, but they are not claimed here. They are in
`SideResults.lean`:

- *Free chosen-filler structures:*
  - `Paper.chosen`
  - `Paper.shapes`
  - `Paper.circleExample`
  - `Paper.decorated`
- *Naturality under all Kan maps:*
  - `Paper.ordinary`
  - `Paper.diagonal`
  - `Paper.retract`
- *Ordered quasicategories and their cores:*
  - `Paper.comparisons`
  - `Paper.components`
  - `Paper.positive`
  - `Paper.noBoundarySummand`
  - `Paper.noSurvival`
  - `Paper.boundarySphere`
  - `Paper.poset`
  - `Paper.presheaf`
- *Realization and singular comparisons:*
  - `Paper.endpoints`
  - `Paper.singularPaths`
  - `Paper.singularGroups`
- *λ-calculus side conditions:*
  - `Paper.full`
  - `Paper.separation`
  - `Paper.lambdaCarrier`
- *Bicategorical defect calculus:*
  - `Paper.faceDefect_equation`
  - `Paper.defect_propagation`

**Other material that is not a target:**

- geometric-realization formulas for realized tracks;
- the biequivalence to the path bigroupoid;
- the π₂-torsor description of 2-cell classes;
- the λ-model examples.

**No bridge between the two settings.** No selected result constructs a native Kan complex from a
Mathlib Kan complex, or identifies the native model with Mathlib's Kan-complex interface. The
coherence targets are statements about every native Kan complex. Existence of a recipe on every
native `K` is part of `unique`.

## Verification status

These are separate checks. Only the first was Palomar's own.

1. **Earlier protected Palomar verification (base snapshot only).** At base commit
   `8c2b34daebf4d6be0b9d4756643cdfa83c6e4639` (27 targets), Palomar's mechanical verification and
   Challenge rendering passed. It does **not** cover this snapshot. This snapshot has a different
   `comparator.json`, `Challenge.lean` and `Solution.lean`.
2. **Earlier official local Comparator (27-target packet, 2026-12-14).** The official
   `lake comparator` was run in an isolated Linux VM, in export, paranoid and full modes. It does
   not cover this snapshot either.
3. **Local checks of this snapshot.** These are not Palomar checks. They are recorded in
   `PALOMAR-FORM.md` with exact hashes:
   - a fresh pinned build on Linux;
   - the official `lake comparator` (bubblewrap sandbox) in export, `--paranoid` and full modes;
   - a constant-by-constant comparison;
   - an axiom audit;
   - kernel replay;
   - a negative import test;
   - textual hygiene checks.
4. **Palomar preflight or protected verification of this snapshot: not run.**

## Build

```
lake exe cache get        # Mathlib oleans for the pinned revision
lake build                # Challenge, Solution and SideResults
lake comparator --config comparator.json
```

The project-only proof modules are listed in `lakefile.toml`.

## Authorship and AI assistance

The mathematics, the choice of statements and the review are the authors' own. Most of the Lean
code was written by AI coding agents (including Claude Code) under the authors' direction. See
`formalization.yaml`.
