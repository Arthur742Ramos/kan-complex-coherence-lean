# Automatic coherence for fixed-filler path structures on Kan complexes

A Lean 4 / Mathlib formalization with **27 Comparator targets** that are checked independently.
`Challenge.lean` imports only Mathlib and states all 27 theorems with readable definitions. `Solution.lean`
proves them. `comparator.json` selects exactly these 27 names and permits only the axioms `propext`,
`Quot.sound` and `Classical.choice`.

- Toolchain: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 9 packages are pinned in `lake-manifest.json`.
- Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy de Queiroz.
- Maintainer: Arthur Freitas Ramos.
- License: MIT (`LICENSE`). One file is adapted from earlier Mathlib under Apache 2.0, as stated in its header
  (`AutomaticCoherence/Compat/NNSimplex.lean`).

## Main result

**For every native Kan complex with chosen horn fillers, the path operations defined by the specific
ordered horns fixed in `Recipe` satisfy the bigroupoid laws, up to equality of 2-cell classes**
(`Paper.Front.bigroupoid`).

The setting is a *native* Kan complex `K`. It is a simplicial set given by face and degeneracy functions.
It comes with a fixed filler function `K.fill` for every horn, together with its specification `fill_spec`.
These are called the chosen fillers. Paths are 1-simplices with fixed endpoints (`PathSpace`). 2-cells
`Path2 p q` are 2-simplices with faces `p`, `q` and the degenerate edge.

A `Recipe K` records the following operations:

- composition `mul` and its composition triangle `tau`;
- inverse `inv` and vertical composition `vert` of 2-cells;
- left whiskering `wl` and right whiskering `wr`;
- the associator `assoc`;
- the auxiliary triangles `U` and `V` and the pentagon front face `front`.

Each operation's result must be the chosen filler, or a face of the chosen filler, of an explicitly
ordered horn. These are the `Takes` and `Row` equations in `Challenge.lean`. A `Units K A` supplies left
and right unitors, which must also be chosen comparisons.

For a fixed `K`, these equations determine a unique recipe and unique unit data
(see `recipe_eq` and `units_eq` in `Solution.lean`). This does not cover alternative horn
orderings or choices of missing index. No selected result identifies the native model
with Mathlib's Kan-complex interface.

For every native `K` and its unique recipe, `bigroupoid` proves the following:

- **Unitors exist:** `Nonempty (Units K A)`.
- For every choice of unitors, these statements hold **up to `Equal3`**:
  - `Equal3` is an equivalence relation on parallel 2-cells;
  - vertical composition respects `Equal3` and is associative, unital and invertible;
  - whiskering respects `Equal3` and is functorial;
  - the unitors are natural, whiskering has its associativity forms, and interchange holds;
  - the **pentagon** and the **triangle identity** hold;
  - every edge has an inverse up to 2-cells.

`Equal3 η θ` means that a single 3-simplex has faces `(ε_b, θ, η, ρ_p)` in that order.
`Paper.Front.witnesses` supplies the companion data:

- one fixed recipe for every `K`;
- for every `K`, explicit 3-simplices whose faces display the mixed-whiskering square;
- for every `K`, explicit 3-simplices whose faces display the pentagon front face.

`witnesses` also proves that these 3-simplices are **preserved on the nose by every `Strict` map**, meaning
every map that sends chosen fillers to chosen fillers.

### Three notions that are not interchangeable

- **Chosen fillers** are data: `KanComplex.fill` for native complexes and `Choice.fill` for Mathlib
  simplicial sets. A recipe is pinned down by equations on chosen fillers, not by the mere existence of
  fillers.
- **Equality of 2-cell classes** is `Equal3`. The bigroupoid laws are *not* stated as equalities of
  simplices. They are identifications by one 3-simplex with degenerate outer faces. Three statements
  depend only on these classes, not on representative simplices:
  - the `bigroupoid` laws;
  - `shells`;
  - the uniqueness part of `comparisons`.
- **Natural filler assertions** come in two strengths:
  - Naturality *for strict maps*, which preserve chosen fillers, is proved: `witnesses`, and `Universal`,
    `Represents` and `Parametric` in `chosen`.
  - Naturality *under every map of Kan complexes* (`Extends`) is characterized and is mostly **impossible**.
    `ordinary` shows that it holds exactly for retracts. `horns` shows that a horn inclusion `Λ[n+1,i] → Δ[n+1]`
    has such a natural filler **iff `n = 0`**.

## Reusable comparison and coherence principles

1. **Fixed-shell comparison** (`Paper.Front.shells`). Suppose four tetrahedra `S, Γ, Y_s, Y_l` have the
   displayed faces. Then `Equal3 Ps Pl ↔ Equal3 F ι`, where `ι.simplex = ρ_t`. The equivalence holds in
   any native Kan complex, for arbitrary fixed shells. The hypotheses are face equations only; they do not
   require the shells to be chosen fillers.
2. **Defect calculus in any bicategory** (`Paper.faceDefect_equation` and `Paper.defect_propagation`). These
   hold in any Mathlib `Bicategory`:
   - Given a schedule equation for the structure isomorphisms and a tetrahedron equation for the 2-cells,
     the face defects compose to equal composites.
   - If the two whiskerings are injective on endomorphisms, then any three trivial defects force the
     fourth to be trivial.
3. **Comparisons in ordered quasicategories** (`Paper.comparisons`). Suppose `X` satisfies `Ordered`: it is
   a quasicategory whose left mapping spaces are empty or contractible. Then three facts hold:
   - its core is Kan;
   - in every left mapping space of the core, any two 0-simplices are joined by an edge;
   - any two such edges are compared by a 2-simplex whose face 2 is the source degeneracy.
4. **Free chosen-filler structures and their obstruction theory** (`Paper.chosen`). Every simplicial set
   `A` has a free choice structure `F` with a unit `j : A ⟶ F.X`. The theorem proves these properties:
   - `F` is universal among choice structures under strict maps;
   - `F` represents strictly natural operations;
   - `F` is parametric in boundary families;
   - every boundary fiber is Kan, and it is contractible when `A` is weakly contractible;
   - every boundary of `F.X` extends iff `A` is weakly contractible (`WeakPoint`);
   - in dimension 1 the extension condition is `π₀ A` subsingleton;
   - in dimension `n+2` it is that `π_{n+1}` of `|A|` is trivial at every point.

## Concrete obstructions and their exact scope

| Declaration | Exactly what is proved |
|---|---|
| `Paper.horns` | A horn inclusion `Λ[n+1,i] ⟶ Δ[n+1]` has a filler natural under all maps of Kan complexes iff `n = 0`. |
| `Paper.ordinary` | An inclusion has such a natural extension iff it has a retraction. |
| `Paper.circleExample` | Take the free choice structure on the simplicial circle `Δ[1] ⊔_{∂Δ[1]} Δ[0]`. Every 3-dimensional boundary extends. **One specific** 2-dimensional boundary does not: two degenerate edges at the base point and the loop. |
| `Paper.noBoundarySummand` | For `Ordered X`, the core of `X` is not isomorphic to `Sing|∂Δ[n+2]| ⨿ Δ[0]`, for any `n`. |
| `Paper.noSurvival` | For `Ordered X`, no injection exists from `π_{n+1}(S^{n+1})` into `π_{n+1}` of the realized core, at some base point of the sphere. |
| `Paper.full` | A set `X` admits `F : X → X → X` and `G : (X → X) → X` with `F (G f) = f` for all `f` **iff `X` has exactly one element**. No extensionality or nonemptiness is assumed. |
| `Paper.separation` | The combinators `I` and `K` are closed, βη-normal, and not βη-convertible. |
| `Paper.diagonal`, `Paper.retract` | For Kan `X`, a π₀-surjective map `X ⟶ X^X`, or a homotopy section `X^X ⟶ X` of a map `X ⟶ X^X`, exists **iff `X` is contractible to a vertex**. |

`full` says that "full-function" set models are trivial. This release makes **no** claim about non-trivial
models of that kind.

## The 27 targets grouped by role

All 27 targets are stated in `Challenge.lean` and proved in `Solution.lean`.

| Role | Targets | Main hypotheses |
|---|---|---|
| **Coherence of chosen-filler path structures** (native Kan complexes) | `Paper.Front.bigroupoid`, `Paper.Front.witnesses`, `Paper.Front.shells` | `bigroupoid`: any native `K` and its unique `A : Recipe K`. `witnesses`: none (existential); naturality only for `Strict` maps. `shells`: the four ordered `Faces` hypotheses and `ι.simplex = ρ_t`. |
| **Bicategorical defect calculus** | `Paper.faceDefect_equation`, `Paper.defect_propagation` | Any `Bicategory`. The schedule and tetrahedron equations (`faceDefect_equation`); injective whiskerings and one composite equation (`defect_propagation`). |
| **Free choice structures and obstruction theory** | `Paper.chosen`, `Paper.shapes`, `Paper.circleExample`, `Paper.decorated` | An arbitrary `A : SSet.{0}`. `decorated` adds unused-face decorations and shows that they can change fillers. |
| **Naturality under all Kan maps** | `Paper.ordinary`, `Paper.horns`, `Paper.diagonal`, `Paper.retract` | Arbitrary `i : A ⟶ B`. Kan `X`. |
| **Ordered quasicategories and their cores** | `Paper.comparisons`, `Paper.components`, `Paper.positive`, `Paper.noBoundarySummand`, `Paper.noSurvival`, `Paper.boundarySphere`, `Paper.poset`, `Paper.presheaf` | `Ordered X` where stated. `boundarySphere` is unconditional: `S^{n+1} ≃ₜ |∂Δ[n+2]|`. `poset`: an arbitrary partial order. `presheaf`: an arbitrary `S`. |
| **Realization and singular comparisons** | `Paper.endpoints`, `Paper.singularPaths`, `Paper.singularGroups` | Kan `X` (`endpoints`). An arbitrary topological space `T`. |
| **λ-calculus side conditions** | `Paper.full`, `Paper.separation`, `Paper.lambdaCarrier` | None beyond the stated data. |

## Scope

This release does **not** formalize the whole of the authors' manuscript, which is unpublished. It covers
only the 27 statements above. The `R..` labels in docstrings refer to the authors' internal obligation map.

The following parts are proved elsewhere in the source tree but are **not** Comparator targets here, so
they are not claimed:

- geometric-realization formulas for realized tracks;
- the biequivalence to the path bigroupoid;
- the π₂-torsor description of 2-cell classes;
- the λ-model and `NG × K(A,2)` example computations;
- decorated word search.

Every Comparator target is stated over Mathlib definitions or over the readable definitions in
`Challenge.lean`. `FrontDefinitions.lean` and `PaperDefinitions.lean` contain the same definitions verbatim
for the Solution side.

## Verification status

**Earlier official local Comparator (not Palomar).** The official `lake comparator` was run on 2026-12-14 on
exactly these sources, identified by `SHA256SUMS` sha256 `629ec7e3…`. The environment was an isolated
Linux VM: Debian 13 aarch64, no network, bubblewrap 0.12.0 as an unprivileged user, and the official Lean
v4.35.0 Linux release. It reported "Your solution is okay!" in four configurations:

- export mode;
- `--paranoid` with six kernels: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and the Lean default
  kernel;
- full mode, with build and export inside the sandbox;
- full mode after deleting the project build, so that all 721 project modules were compiled on Linux.

In the cold run the pinned dependency packages were not recompiled. The logs are in the separate evidence
archive.

**Release-candidate re-verification (not official).** The release candidate was rebuilt on x86_64 Linux
with the pinned toolchain. The following checks were run, with logs in the evidence archive:

- Challenge compiled in isolation;
- the negative import test (importing project modules fails);
- constant-by-constant comparison of everything reachable from the 27 statements;
- axiom audit;
- `Lake.Check.compareAt`;
- kernel replay with `leanchecker`;
- textual policy checks.

**Palomar's protected checks have not been run.**

## Build

```
lake exe cache get        # Mathlib oleans for the pinned revision
lake build Challenge Solution
lake comparator --config comparator.json
```

Project-only proof modules are listed in `lakefile.toml`.

## Authorship and AI assistance

The mathematics, the choice of statements and the review are the authors' own. Most of the Lean code was
written by AI coding agents (including Claude Code) under the authors' direction. See
`formalization.yaml`.
