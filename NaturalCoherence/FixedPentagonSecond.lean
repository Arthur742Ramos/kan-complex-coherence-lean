module

public import NaturalCoherence.FixedPentagon

@[expose] public section


/-!
# The second native pentagon transport is a shell output (Appendix B)

`FixedPentagon.lean` shows that the first pentagon transport `KanComplex.pentagonTransportFirst`
is the `Shell.output` of every compatible fixed shell with its four prescribed faces
(`pentagonTransportFirst_eq_output`), exhibits such a shell (`pentagonFirstShell`) and deduces the
two-sided filling criterion (`pentagonFirst_fillable_iff`). This file does the same for the second
transport `KanComplex.pentagonTransportSecond` (missing index `3`):

* `pentagonSecondFaces`: the faces `0, 1, 2, 4` (and the out-of-range default) of the adapter:
  the duplicated-middle tetrahedron of `whiskerLeftCompTriangleExact q r s`, the filler
  tetrahedron of `whiskerRightTriangle (associatorPath2 p q r) s`, the first transport, and
  `triangleComparisonInverseExact (assocTriangle p q r) (compTriangle p (q · r))`.
* `pentagonTransportSecond_eq_output`: for every compatible shell `D` whose faces away from `3`
  are these, `(pentagonTransportSecond p q r s).simplex = Shell.output K D 3`.
* `pentagonSecondHorn`, `pentagonSecondShell`, `pentagonSecondShell_facet`: such a shell exists
  (the shell of the chosen filler of the adapter's horn).
* `pentagonTransportSecond_eq_face`: the adapter's result is face `3` of an actual `4`-simplex
  whose other faces are the four prescribed tetrahedra.
* `pentagonSecond_fillable_iff`: such a shell has a filler iff its prescribed face `3` is joined
  to the transported tetrahedron by a track (both directions, from `Shell.fillable_iff`).
* `pentagonFirstShell_isFiller`, `pentagonSecondShell_isFiller`,
  `pentagonSecondShell_facet_two`: the two shells are filled by the chosen horn fillers, and the
  prescribed face `2` of the second shell is face `2` of the first shell (the two transports are
  chained through actual `4`-simplices).
* Strict naturality: `Hom.pentagonSecondFaces_map` (the prescribed faces are carried to the
  prescribed faces at corresponding data) and `Hom.pentagonSecondShell_map` (the image of the
  shell is the shell at the image data, at every index).
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

section ShellView

variable {K : NKan}

/-- The faces `0, 1, 2, 4` (and the out-of-range default) used by `pentagonTransportSecond`. -/
def pentagonSecondFaces {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) (i : ℕ) : K.Simplex 3 :=
  if i = 0 then (duplicatedMiddle K (K.whiskerLeftCompTriangleExact q r s)).simplex
  else if i = 1 then
    (K.whiskerRightTriangleFillerTetrahedron (K.associatorPath2 p q r) s).simplex
  else if i = 2 then (K.pentagonTransportFirst p q r s).simplex
  else (K.triangleComparisonInverseExact (K.assocTriangle p q r)
    (K.compTriangle p (K.compPath q r))).simplex

/-- **The second pentagon transport is a shell output.** For every compatible fixed shell `D`
whose faces away from `3` are those of the adapter, the adapter's result is `Shell.output K D 3`. -/
lemma pentagonTransportSecond_eq_output {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (D : Shell K.toSimplicialSet 2) (h : ∀ i, i ≠ 3 → D.facet i = pentagonSecondFaces p q r s i) :
    (K.pentagonTransportSecond p q r s).simplex = Shell.output K D 3 (by omega) := by
  dsimp only [KanComplex.pentagonTransportSecond, fillFour, Shell.output]
  congr 2
  apply horn_ext
  intro i hi
  exact (h i hi).symm

/-- The horn of the second pentagon transport (the `fillFour` horn), as a definition. -/
def pentagonSecondHorn {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Horn K.toSimplicialSet 3 3 where
  missing_le := by omega
  facet i _ := pentagonSecondFaces p q r s i
  compatibility := by
    let A := duplicatedMiddle K (K.whiskerLeftCompTriangleExact q r s)
    let B := K.whiskerRightTriangleFillerTetrahedron (K.associatorPath2 p q r) s
    let C := K.pentagonTransportFirst p q r s
    let D := K.triangleComparisonInverseExact (K.assocTriangle p q r)
      (K.compTriangle p (K.compPath q r))
    intro i j hi hj hn hnj hlt
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [pentagonSecondFaces] using B.face0.trans A.face0.symm
    · simpa [pentagonSecondFaces] using C.face0.trans A.face1.symm
    · simpa [pentagonSecondFaces] using D.face0.trans A.face3.symm
    · simpa [pentagonSecondFaces] using C.face1.trans B.face1.symm
    · simpa [pentagonSecondFaces] using D.face1.trans B.face3.symm
    · simpa [pentagonSecondFaces] using D.face2.trans C.face3.symm

/-- A compatible fixed shell satisfying the hypothesis of `pentagonTransportSecond_eq_output`: the
shell of the chosen filler of `pentagonSecondHorn`, with the adapter's default beyond index `4`. -/
def pentagonSecondShell {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Shell K.toSimplicialSet 2 :=
  (Shell.ofSimplex (K.fill (pentagonSecondHorn p q r s))).withDefault
    (K.triangleComparisonInverseExact (K.assocTriangle p q r)
      (K.compTriangle p (K.compPath q r))).simplex

lemma pentagonSecondShell_facet {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    ∀ i, i ≠ 3 → (pentagonSecondShell p q r s).facet i = pentagonSecondFaces p q r s i := by
  intro i hi
  by_cases h : i ≤ 4
  · rw [pentagonSecondShell, Shell.withDefault_facet_of_le _ _ h]
    exact K.fill_spec (pentagonSecondHorn p q r s) h hi
  · rw [pentagonSecondShell, Shell.withDefault_facet_of_lt _ _ (by omega)]
    simp [pentagonSecondFaces, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

/-- The adapter's result is a face of an actual `4`-simplex whose other faces are the four
prescribed tetrahedra. -/
lemma pentagonTransportSecond_eq_face {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (K.pentagonTransportSecond p q r s).simplex = (pentagonSecondShell p q r s).facet 3 := by
  rw [pentagonTransportSecond_eq_output p q r s _ (pentagonSecondShell_facet p q r s),
    pentagonSecondShell, Shell.withDefault_facet_of_le _ _ (by omega)]
  unfold Shell.output
  congr 2
  exact horn_ext fun i hi => pentagonSecondShell_facet p q r s i hi

/-- Consequently (Appendix B, both directions) such a shell has a filler iff its prescribed face
`3` is joined to the adapter's transported tetrahedron by a track. -/
theorem pentagonSecond_fillable_iff {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (D : Shell K.toSimplicialSet 2) (h : ∀ i, i ≠ 3 → D.facet i = pentagonSecondFaces p q r s i) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet 3) (K.pentagonTransportSecond p q r s).simplex T := by
  rw [pentagonTransportSecond_eq_output p q r s D h]
  exact Shell.fillable_iff D (k := 3) (by omega)

/-- The first shell is filled by the chosen filler of its horn. -/
lemma pentagonFirstShell_isFiller {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonFirstShell p q r s).IsFiller (K.fill (pentagonFirstHorn p q r s)) := by
  intro i hi
  rw [pentagonFirstShell, Shell.withDefault_facet_of_le _ _ hi]
  rfl

/-- The second shell is filled by the chosen filler of its horn. -/
lemma pentagonSecondShell_isFiller {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonSecondShell p q r s).IsFiller (K.fill (pentagonSecondHorn p q r s)) := by
  intro i hi
  rw [pentagonSecondShell, Shell.withDefault_facet_of_le _ _ hi]
  rfl

/-- The two shells are chained: the prescribed face `2` of the second shell is the output face
`2` of the first shell. -/
lemma pentagonSecondShell_facet_two {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonSecondShell p q r s).facet 2 = (pentagonFirstShell p q r s).facet 2 := by
  rw [pentagonSecondShell_facet p q r s 2 (by omega), ← pentagonTransportFirst_eq_face]
  rfl

end ShellView

/-! ### Strict naturality -/

namespace Hom

variable {K L : NKan} (F : Hom K L)

variable {a b c d e : K.Obj} {a' b' c' d' e' : L.Obj}
  (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
  (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
  (s' : L.PathSpace d' e')
  (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
  (hr : r'.simplex = F.map 1 r.simplex) (hs : s'.simplex = F.map 1 s.simplex)
include hp hq hr hs

/-- The prescribed faces of the second transport are carried to the prescribed faces at
corresponding data. -/
lemma pentagonSecondFaces_map (hd : d' = F.map 0 d) (i : ℕ) :
    pentagonSecondFaces p' q' r' s' i = F.map 3 (pentagonSecondFaces p q r s i) := by
  unfold pentagonSecondFaces
  split_ifs
  · exact F.duplicatedMiddle_map _ _ (F.whiskerLeftCompTriangleExact_map q r s q' r' s' hq hr hs)
  · exact F.whiskerRightTriangleFillerTetrahedron_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr)
      (F.associatorPath2_map _ _ _ _ _ _ hp hq hr) hs
  · exact F.pentagonTransportFirst_map p q r s p' q' r' s' hp hq hr hs
  · exact F.triangleComparisonInverseExact_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr) (F.compPath_map _ _ _ _ hq hr)
      (F.assocTriangle_map _ _ _ _ _ _ hp hq hr)
      (F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr))

/-- **Strict naturality of the second shell**: the image of `pentagonSecondShell` is the second
shell at the image data, at every index. -/
lemma pentagonSecondShell_map (hd : d' = F.map 0 d) (i : ℕ) :
    (pentagonSecondShell p' q' r' s').facet i =
      ((pentagonSecondShell p q r s).map F).facet i := by
  have hfill : F.map 4 (K.fill (pentagonSecondHorn p q r s)) =
      L.fill (pentagonSecondHorn p' q' r' s') := by
    rw [F.map_fill]
    congr 1
    apply horn_ext
    intro j hj
    exact (F.pentagonSecondFaces_map p q r s p' q' r' s' hp hq hr hs hd j).symm
  rw [Shell.map_facet]
  by_cases h : i ≤ 4
  · rw [pentagonSecondShell, pentagonSecondShell, Shell.withDefault_facet_of_le _ _ h,
      Shell.withDefault_facet_of_le _ _ h, Shell.ofSimplex_facet, Shell.ofSimplex_facet,
      F.map_face 3 i _ h, hfill]
  · rw [pentagonSecondShell, pentagonSecondShell, Shell.withDefault_facet_of_lt _ _ (by omega),
      Shell.withDefault_facet_of_lt _ _ (by omega)]
    exact F.triangleComparisonInverseExact_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr) (F.compPath_map _ _ _ _ hq hr)
      (F.assocTriangle_map _ _ _ _ _ _ hp hq hr)
      (F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr))

end Hom

end NKan

end NaturalCoherence
