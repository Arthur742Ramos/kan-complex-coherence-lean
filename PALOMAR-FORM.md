# Palomar submission: exact form values

Use these values when you fill in the Palomar form. This session has not submitted anything.

| Field | Value |
|---|---|
| Project name | Automatic coherence for fixed-filler path structures on Kan complexes |
| Authors | Arthur Freitas Ramos; David Barros Hulak; Ruy de Queiroz |
| Responsible maintainer | Arthur Freitas Ramos |
| License | MIT (`LICENSE`) |
| Lean toolchain | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| Mathlib revision | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Comparator config | `comparator.json` |
| Challenge module | `Challenge` (`Challenge.lean`, imports only Mathlib) |
| Solution module | `Solution` (`Solution.lean`) |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |
| Number of targets | 27 |
| Metadata file | `formalization.yaml` (schema v0.4) |
| Proof-input manifest | `SHA256SUMS`: 726 files, sha256 `629ec7e37c37b19c008b735cc49cd9e55dd7cb1676475212a2673eaf59cd9a25` |
| Challenge.lean sha256 | `e4661ff482342c7d97be9f4009b8788158f44b389fea583c0087eb3e6d0cd62e` |
| Solution.lean sha256 | `99e02a18f540cdd2d8303118ff92a1efe12f3559994a8d76201167f8d400c5bd` |
| comparator.json sha256 | `0ac3f3b808a392fc9215de33b22852d0256274f6694960eb095a36dac40d47ac` |

## Target names, in `comparator.json` order

1. `Paper.Front.witnesses`
2. `Paper.Front.bigroupoid`
3. `Paper.Front.shells`
4. `Paper.ordinary`
5. `Paper.horns`
6. `Paper.full`
7. `Paper.diagonal`
8. `Paper.components`
9. `Paper.positive`
10. `Paper.boundarySphere`
11. `Paper.noBoundarySummand`
12. `Paper.chosen`
13. `Paper.retract`
14. `Paper.comparisons`
15. `Paper.poset`
16. `Paper.shapes`
17. `Paper.circleExample`
18. `Paper.decorated`
19. `Paper.separation`
20. `Paper.lambdaCarrier`
21. `Paper.endpoints`
22. `Paper.singularPaths`
23. `Paper.singularGroups`
24. `Paper.presheaf`
25. `Paper.noSurvival`
26. `Paper.faceDefect_equation`
27. `Paper.defect_propagation`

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

For every Kan complex with chosen horn fillers (a native simplicial set with a fixed filler function), the unique recipe of path operations fixed by the stated ordered chosen-horn equations (composition, inverse and vertical composition of 2-cells, whiskerings, associator) admits chosen unitors and satisfies all bigroupoid axioms (pentagon, triangle, interchange, naturality, invertibility) up to Equal3, the identification of parallel 2-cells by one 3-simplex with degenerate outer faces (Paper.Front.bigroupoid).
