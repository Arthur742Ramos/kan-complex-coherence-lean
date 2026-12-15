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

Fix a native Kan complex `K` with a chosen filler for every horn (defined below). Composition of
paths, inverse and vertical composition of 2-cells, the two whiskerings and the associator are
defined as chosen fillers of specific, explicitly ordered horns, or faces of such fillers. These
equations are collected in `Recipe K`. Then:

1. **Coherence up to `Equal3`** (`Paper.Front.bigroupoid`). For every `A : Recipe K`, the statement
   has two parts:
   - **Unitors exist:** `Nonempty (Units K A)`. This existence statement is part of `bigroupoid`.
   - **The laws hold:** for every choice of unitors, every bicategory axiom holds up to `Equal3`.
     This covers the pentagon, the triangle identity, interchange, naturality of the unitors and
     associator, and functoriality of whiskering. 2-cells are invertible by the chosen inverse, and
     every edge is invertible up to 2-cells.
2. **Strictly preserved witness families** (`Paper.Front.witnesses`). There exist families of
   tetrahedra `M` and `P`, for the mixed-whiskering diagram and the pentagon front face
   respectively, with prescribed ordered faces relative to the chosen-horn recipe `R K`. Every
   `Strict` map, one that sends chosen fillers to chosen fillers, preserves the supplied families
   `M` and `P` exactly (on the nose).
   - Explicit chosen-horn formulas are given for the recipe operations that appear in the faces
     (`Recipe`). The witnesses themselves are only asserted to exist.
   - The theorem imposes no chosen-filler equation on `M` or `P`, asserts no uniqueness of
     them, and asserts no naturality under arbitrary maps of Kan complexes.
3. **Non-vacuity and determinacy of the hypotheses** (`Paper.Front.unique`). For every `K`:
   - a `Recipe K` exists;
   - any two recipes are equal;
   - for a recipe, any two `Units` are equal. It does not assert that unitors exist; that is part
     of `bigroupoid`.

   So the hypotheses of `bigroupoid` are satisfiable for every `K`, and the `R K` of `witnesses` is
   the recipe of `K`.
4. **Fixed-shell comparison** (`Paper.Front.shells`). Suppose four tetrahedra `S, Γ, Y_s, Y_l` have
   the displayed ordered faces. Then `Equal3 Ps Pl ↔ Equal3 F ι`, where `ι.simplex = ρ_t`. The
   hypotheses are face equations only; the shells need not be chosen fillers.
5. **An illustration in Mathlib's setting** (`Paper.horns`). This statement is about Mathlib's ordinary
   simplicial sets and `SSet.KanComplex`, not about the native construction. A horn inclusion
   `Λ[n+1,i] ⟶ Δ[n+1]` has a filler natural under *every* map of Kan complexes (`Paper.Extends`)
   iff `n = 0`. It contrasts with the exact preservation under strict maps proved for the supplied native witness families.
   No selected result relates the two settings.

### The native setting, precisely

A native `SimplicialSet` has a type of `n`-simplices for every `n : Nat`. Its face and degeneracy
maps are **total functions of a `Nat` index**. The axioms in the structure constrain them only for
in-range indices, so the values at out-of-range indices are unconstrained.

A native `KanComplex` adds the following:

- a filler function `K.fill` for every horn `Horn K n missing` (`missing ≤ n + 1`, all `n ≥ 0`);
- the specification `fill_spec`.

A native horn supplies a facet for every index `i ≠ missing`. This includes indices `i > n + 1`,
which no compatibility condition constrains. The chosen filler may depend on these extra facets, and
`Takes` and `Row` specify them as well.

Paths are 1-simplices with fixed endpoints (`PathSpace`). 2-cells `Path2 p q` are 2-simplices with
faces `p`, `q` and the degenerate edge. `Equal3 η θ` means that a single 3-simplex has faces
`(ε_b, θ, η, ρ_p)` in this order. Here `ε_b = s₁s₀b` and `ρ_p = s₁p`.

### Three notions that are kept apart

- **Chosen fillers** are data (`KanComplex.fill`). A recipe is pinned down by equations on chosen
  fillers, not by the mere existence of fillers. `unique` concerns only the specified ordered horns.
  Other horn orders or other choices of missing index are not covered.
- **Equality of 2-cell classes** is `Equal3`. The bigroupoid laws are not equalities of simplices.
  Each law is an identification by one 3-simplex with degenerate outer faces.
- **Preservation and naturality**:
  - Preservation is asserted only for strict maps, on the nose, and only for the witness families
    `M` and `P` supplied by `witnesses`. These witnesses exist with prescribed faces. They are not
    asserted to be chosen fillers or unique, and no naturality under arbitrary maps is asserted.
  - `horns` is an illustration in Mathlib's ordinary-horn setting.

## Background and related work

The selected statements do not depend on any novelty of the definitions. **No novelty is claimed**
for the existence of a bigroupoid associated with a space or a Kan complex, nor for fixing fillers
to obtain fixed compositions. What is checked here is narrower:

- the stated chosen-horn formulas for the native construction;
- the bigroupoid laws for exactly those operations, up to `Equal3`;
- the existence of witness families, with prescribed faces, for the mixed-whiskering diagram and
  the pentagon front face, which strict maps preserve exactly.

No comparison theorem with any of the constructions below is stated or proved.

- **T. Nikolaus**, *Algebraic models for higher categories*. Indag. Math. (N.S.) 21 (2011), no. 1–2,
  52–75, doi:10.1016/j.indag.2010.12.004; arXiv:1003.1342v2. Statement numbers and quotations refer
  to arXiv v2.
  - Definition 3.1: an algebraic Kan complex is "a simplicial set X together with a distinguished
    filler for each horn in X", and "A map of algebraic Kan complexes is a map that sends
    distinguished fillers to distinguished fillers."
  - Theorem 3.2(1): the forgetful functor `U_A : AlgKan → sSet` has a left adjoint `F_A` "which is
    constructed by iteratively attaching n-simplices as fillers for all horns".
  - §3.2 gives the motivation: an algebraic Kan complex "should have fixed fillers for all horns, and
    thus fixed compositions and inverses of cells".
  - Our native `KanComplex` and `Strict` are a different construction in the same spirit, not
    literally Nikolaus's definitions. They use `Nat`-indexed total face and degeneracy functions with
    unconstrained out-of-range values, and horns with unconstrained extra facets. No formal
    comparison with algebraic Kan complexes is made.
  - The library also contains a free chosen-filler construction on Mathlib simplicial sets. It is
    not a Comparator target, and no novelty is claimed for it.
- **J. W. Duskin**, *Simplicial matrices and the nerves of weak n-categories I: nerves of
  bicategories*. Theory Appl. Categ. 9 (2001), no. 10, 198–308
  (https://tac.mta.ca/tac/volumes/9/n10/9-10abs.html).
  - The direction is opposite to ours. Duskin assigns a nerve to a bicategory and characterizes the
    simplicial sets that arise as nerves of bicategories and of bigroupoids.
  - Here we go from a native Kan complex with chosen fillers to explicit operations and laws up to
    `Equal3`.
- **K. A. Hardie, K. H. Kamps, R. W. Kieboom**, *A homotopy bigroupoid of a topological space*.
  Appl. Categ. Structures 9 (2001), no. 3, 311–327, Kluwer Academic Publishers,
  doi:10.1023/A:1011270417127.
  - They give an explicit description of a homotopy bigroupoid of a topological space.
  - Here the input is simplicial (a native Kan complex with chosen fillers), and 2-cells are
    2-simplices compared by `Equal3`.

## The five targets grouped by role

All five targets are stated in `Challenge.lean` and proved in `Solution.lean`.

| Role | Target | Hypotheses |
|---|---|---|
| Coherence up to `Equal3`, including existence of unitors | `Paper.Front.bigroupoid` | Any native `K` and any `A : Recipe K`. The laws hold for every `u : Units K A`. |
| Existence of strictly preserved witness families | `Paper.Front.witnesses` | None (existential over a recipe family `R` and witness families `M`, `P` with prescribed faces). Preservation is for `Strict` maps only. No chosen-filler equation or uniqueness is asserted for `M`, `P`. |
| Non-vacuity and determinacy of the recipe; uniqueness of unitors | `Paper.Front.unique` | Any native `K`. |
| Comparison lemma for `Equal3` | `Paper.Front.shells` | Four ordered `Faces` hypotheses and `ι.simplex = ρ_t`. |
| Illustration in Mathlib's ordinary-horn setting | `Paper.horns` | Mathlib simplicial sets, any `n` and `i`. |

## What is not claimed

This release does **not** formalize the whole of the authors' unpublished manuscript. It claims only
the five statements above. The `R..` labels in docstrings refer to the authors' internal obligation
map.

No selected statement constructs a native Kan complex from a Mathlib Kan complex, or relates the two
settings.

**Excluded former targets.** These were targets of the 27-target base commit `8c2b34d`. They are
kept, with unchanged statements and proofs, in `SideResults.lean`, which `lake build` builds. They
are not Comparator targets and are not claimed:

- `Paper.ordinary`
- `Paper.full`
- `Paper.diagonal`
- `Paper.components`
- `Paper.positive`
- `Paper.boundarySphere`
- `Paper.noBoundarySummand`
- `Paper.chosen`
- `Paper.retract`
- `Paper.comparisons`
- `Paper.poset`
- `Paper.shapes`
- `Paper.circleExample`
- `Paper.decorated`
- `Paper.separation`
- `Paper.lambdaCarrier`
- `Paper.endpoints`
- `Paper.singularPaths`
- `Paper.singularGroups`
- `Paper.presheaf`
- `Paper.noSurvival`
- `Paper.faceDefect_equation`
- `Paper.defect_propagation`

## Verification status

Each check below applies to the **proof inputs**: the 727 files listed in `SHA256SUMS`, which
include `Challenge.lean`, `Solution.lean`, `comparator.json`, the lakefile, the manifest and the
toolchain. Each check ran at the commit stated with it. The proof inputs are identical at `b9d9cfb`,
`8b70dab` and `7dd4818`. The present documentation revision changes doc comments in two proof inputs: `Challenge.lean` and `Solution.lean`. No statement, definition or proof changes.
None of the checks below has been re-run on this revision.

1. **Hosted Palomar preflight, at `8b70dab`: passed.** This is the maintainer-dispatched
   `palomar-preflight.yml` run, with profile `palomar-standard-v1` and pipeline `e54accd`. It is a
   predictive mechanical check, not a protected registry verification. It covers no rendering and no
   editorial review.
2. **Local checks, at `b9d9cfb`.** These are not Palomar checks. Details and hashes are in
   `PALOMAR-FORM.md`:
   - a fresh pinned build;
   - the official `lake comparator` in export, `--paranoid` and full modes;
   - a constant comparison;
   - an axiom audit;
   - kernel replay;
   - a local reproduction of the Challenge-render steps.
3. **Earlier protected Palomar verification, of a different snapshot.** Palomar's mechanical
   verification and Challenge rendering passed at the 27-target base `8c2b34d`. That run does not
   cover this snapshot.
4. **Earlier five-target snapshot:** Protected mechanical verification and Challenge rendering
   passed at `4a72bff`. Editorial review requested a narrower account of `Paper.Front.witnesses`.
   That snapshot was not registered.
5. **Not run for this snapshot:** Palomar protected verification, protected rendering, editorial
   review and registration.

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
