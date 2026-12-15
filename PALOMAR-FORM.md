# Palomar submission: exact form values (focused five-target revision)

Use these values when you fill in the Palomar form. Nothing has been submitted to Palomar from this
revision. Palomar protected verification of this snapshot has not been run.

| Field | Value |
|---|---|
| Project name | Chosen-horn coherence for Kan complexes with chosen fillers |
| Authors | Arthur Freitas Ramos; David Barros Hulak; Ruy de Queiroz |
| Responsible maintainer | Arthur Freitas Ramos |
| License | MIT (`LICENSE`) |
| Lean toolchain | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| Mathlib revision | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Comparator config | `comparator.json` |
| Challenge module | `Challenge` (`Challenge.lean`, imports only Mathlib) |
| Solution module | `Solution` (`Solution.lean`) |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |
| Number of targets | 5 |
| Metadata file | `formalization.yaml` (schema v0.4) |
| Proof-input manifest | `SHA256SUMS`: 727 files, SHA-256 `19973458d05845150048516a6829486bc8d3246ee23c9fd613667ba59ae67cb3` |
| Challenge.lean sha256 | `04c9bd54ea52bc1a43d31bb0292c04f24ec721a354f0175465f980a7f8693572` |
| Solution.lean sha256 | `2ad9368598d02f317be630dac8c1c300368c9e45cc36e80e28cab605eba5e030` |
| comparator.json sha256 | `e300988bd5752582f287c609845c3395a44287d47147342993b3b5146e86eb9b` |

The commit to submit is the commit that contains this file. It is given in the pull request, because
a file cannot record the hash of the commit that contains it.

## Target names, in `comparator.json` order

1. `Paper.Front.unique`
2. `Paper.Front.witnesses`
3. `Paper.Front.bigroupoid`
4. `Paper.Front.shells`
5. `Paper.horns`

`witnesses`, `bigroupoid`, `shells` and `horns` are byte-identical to their statements at base
commit `8c2b34d`. The native definitions they use are also byte-identical. `unique` is new. The
present revision rewrites only doc comments in the Lean files; all statement text is unchanged.

`witnesses` asserts the existence of families of tetrahedra `M` and `P`, for the mixed-whiskering
diagram and the pentagon front face respectively, with prescribed ordered faces relative to the
chosen-horn recipe, and that strict filler-preserving maps preserve the supplied families exactly.
The chosen-horn formulas are explicit for the recipe operations appearing in the faces. No
chosen-filler equation is imposed on `M` or `P` themselves, and neither uniqueness nor naturality
under arbitrary maps is asserted.

## Which commit each check applies to

Every check below applies to the **proof inputs**: the 727 files tracked in `SHA256SUMS`, as they stood at the stated commit. The proof inputs are identical at `b9d9cfb`, `8b70dab` and
`7dd4818`. The commits between them change only `README.md`, `formalization.yaml` and
`PALOMAR-FORM.md`, which `SHA256SUMS` does not cover. The present revision changes doc comments in `Challenge.lean` and `Solution.lean`, both proof inputs. No statement, definition or
proof changes, but none of the checks below has been re-run on it.

## Hosted Palomar preflight, at `8b70dab` (passed; not a protected verification)

[Run 49445762199](https://github.com/Arthur742Ramos/kan-complex-coherence-lean/actions/runs/49445762199)
was dispatched by the maintainer:

- workflow `palomar-preflight.yml`, profile `palomar-standard-v1`, pipeline `e54accd`;
- mechanical report: `status: pass`, `stage: complete`, no errors, no warnings;
- kernels: con-ron and nanoda;
- licence: MIT detected, matching the declared licence.

It is predictive. It does not include rendering, editorial review or registration.

## Local checks, at `b9d9cfb` (not Palomar)

All checks ran on Linux x86_64 with Lean 4.35.0 (`eb6cafb7`) and Lake 5.0.0.

**Build.** `.lake` was deleted, then:

- `lake exe cache get` exited 0;
- `lake build Challenge Solution SideResults PaperProofs` exited 0 (9772 jobs, 0 errors);
- the only `sorry` warnings are the 5 in `Challenge.lean`.

**Official `lake comparator`** (built into Lake 5.0.0, bubblewrap 0.9.0 sandbox):

| Mode | Result |
|---|---|
| Export (`--challenge-from-export`/`--solution-from-export`) | "Your solution is okay!" |
| `--paranoid` | "Your solution is okay!" All six kernels accepted the solution: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and the Lean default kernel. |
| Full (sandboxed build and export) | "Your solution is okay!" |

The exports have these hashes:

- `Challenge.ndjson`: `2f2636fc715782d2e0867ee6da9e301bd165f35987c07cfdbf10864474107684`
- `Solution.ndjson`: `1821e5ecb3450471e99d59aabe078f44a12f70111b067ce13e938f6e49082f38`

**Supplementary local checks.** All of these passed:

- `Challenge.lean` compiles in isolation against the pinned dependencies only.
- A negative import test confirms that project modules are unavailable to the Challenge.
- A constant-by-constant comparison covered 4067 constants reachable from the 5 statements, with 0
  mismatches.
- An axiom audit found only the permitted axioms for all 5 targets.
- `Lake.Check.compareAt` and `checkAxioms` succeeded.
- `leanchecker` kernel replay succeeded.
- Textual hygiene checks passed, and all 7 negative fixtures were rejected.
- Palomar's own Lean source-requirements inspection (pipeline commit `e54accd`) reports no issues.
- Palomar's own `formalization.yaml` loader (pipeline commit `e54accd`) accepts the revised
  metadata. It was re-run on the earlier documentation revision, with one `formalizes` source and
  three `background` sources. It has not been re-run on the present revision.

**Challenge rendering** (local reproduction of the render pipeline's core steps):

- `render_challenge.py prepare` (pipeline `e54accd`) bound the pushed commit `b9d9cfb` and the
  Challenge hash above, with Verso pinned at `5136a4b`.
- The Palomar workspace lakefile was generated by the pipeline's own `trusted_lakefile`. On it,
  `lake build Challenge:literate` and `lake exe verso-html` both exited 0.
- The pipeline's core-notation audit printed all 5 declarations.
- `render_challenge.py sanitize` exited 0. This includes its check that every compared declaration
  is rendered.
- The rendered `Challenge/index.html` is 1,030,823 bytes.
- Palomar's cgroup-supervised `execute` stage could not run in this container (cgroup v1 memory
  controller), so this is not Palomar's own render run.

## Earlier verification of other snapshots

- Palomar's protected mechanical verification and Challenge rendering passed at the **27-target**
  base commit `8c2b34daebf4d6be0b9d4756643cdfa83c6e4639`. That run does not cover this snapshot.
- An official local `lake comparator` run passed on the 27-target packet on 2026-12-14. It does not
  cover this snapshot either.

## Pinned packages (`lake-manifest.json`)

| package | rev |
|---|---|
| mathlib | 56a005855ea17e0b0958f73ec801ae140b0a1679 |
| plausible | dfa4f38190d07c37e315953e08b90fe2d95b3c24 |
| LeanSearchClient | d6b4c7be5be75ec4917c873ac50c756dc1436372 |
| importGraph | a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93 |
| proofwidgets | df72b022e558978a1c50264cfc4d7fec86fa8e04 |
| aesop | 4a174c490d8707121c4a9290800489f105d85e07 |
| Qq | dce0ad79c486cb1fb504af04f953c3466b0c6db8 |
| batteries | 66e469188fe07963e5cf666c7d4433f45b8131c5 |
| Cli | c24fe6078c630e89b489bffe59b3e20ac30d12c8 |

## One-line summary

For every native Kan complex with chosen horn fillers, the path operations given by explicitly
ordered chosen-horn equations admit chosen unitors and satisfy all bigroupoid axioms up to Equal3,
the identification of parallel 2-cells by one 3-simplex with degenerate outer faces. These
operations exist and are unique, which shows the hypotheses are not vacuous. For the
mixed-whiskering diagram and the pentagon front face there exist witness tetrahedra with
prescribed faces relative to these operations, and every filler-preserving (strict) map preserves
the supplied witness families exactly; the witnesses are not asserted to be chosen fillers,
unique, or natural under arbitrary maps.
