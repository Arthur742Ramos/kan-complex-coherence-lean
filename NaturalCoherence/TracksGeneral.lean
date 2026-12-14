module

public import NaturalCoherence.Tracks
public import NaturalCoherence.FixedShellsLast

@[expose] public section


/-!
# The track criterion for four arbitrary triangles, symmetric in the four faces

`Tracks.lean` proves the track criterion when the faces `d₀` and `d₁` of the boundary are
`2`-cells (`nonempty_tetrahedron_iff_track`, `nonempty_tetrahedron_iff_hornTrack`). This file
proves it for a boundary of **four arbitrary compatible triangles**

  `τ₀ : Triangle p₁₂ p₁₃ p₂₃`, `τ₁ : Triangle p₀₂ p₀₃ p₂₃`,
  `τ₂ : Triangle p₀₁ p₀₃ p₁₃`, `τ₃ : Triangle p₀₁ p₀₂ p₁₂`

(a `∂Δ[3]`-boundary in a native Kan complex; no face is assumed degenerate), and for **each**
choice `k = 0, 1, 2, 3` of the omitted face.

* `TriangleTrack τ σ`: a track between two parallel triangles `τ σ : Triangle p m q`, i.e. a
  tetrahedron with faces `reflPath2 q`, `reflPath2 m`, `σ`, `τ`. `TrackRelated τ σ`: the class of
  the comparison `2`-cell `trianglePath2 τ σ : Path2 m m` in the local groupoid of tracks
  (`VerticalClasses`) is the identity. `trackRelated_iff_path3`, `trackRelated_iff_triangleTrack`,
  `trackRelated_iff_isTrack` identify the three forms: a `Path3` from `trianglePath2 τ σ` to
  `reflPath2 m`, a `TriangleTrack`, and an Appendix B track (`NKan.IsTrack` at `m = 1`).
  Explicit data in both directions: `triangleTrackOfPath3`, `path3OfTriangleTrack`.
* `hornFace0 τ₁ τ₂ τ₃`, `hornFace1 τ₀ τ₂ τ₃`, `hornFace2 τ₀ τ₁ τ₃`, `hornFace3 τ₀ τ₁ τ₂`: the
  triangle read off from three of the faces, namely the remaining face of the chosen filler of
  their horn. Each takes only the three faces as arguments and is parallel to the omitted one.
  `hornTetrahedron0`, …, `hornTetrahedron3`: the chosen filler as a tetrahedron.
* **`nonempty_tetrahedron_iff_face0`, …, `nonempty_tetrahedron_iff_face3`**: a tetrahedron with
  faces `τ₀, τ₁, τ₂, τ₃` exists iff `τ_k` is track-related to `hornFace_k` of the other three.
  `…_path3` are the same statements with `Nonempty (Path3 …)`.
  For `k ≤ 2` this is `Shell.fillable_iff` of Appendix B at `m = 1` (`sphereShell`,
  `nonempty_tetrahedron_iff_filler`, `hornFace_k_simplex_eq_output`). For `k = 3` the last-vertex
  track is obtained directly from two `4`-horns: `replaceFace3` (a tetrahedron with last face `σ`
  and a track `τ₃ ⇒ σ` give a tetrahedron with last face `τ₃`) and `trackOfFace3` (two
  tetrahedra that differ in the last face give a track), both explicit.
* **`track_criterion_tfae`**: the form symmetric in the four faces. The existence of the
  tetrahedron and the four conditions `TrackRelated τ_k (hornFace_k …)` are equivalent.
* `exists_firstTrack_iff_face3`: the first-vertex track of `Shell.fillable_iff_last` exists iff
  the last-vertex condition at `k = 3` holds (both are equivalent to fillability).
* Compatibility with `Tracks.lean`: `hornFace1_simplex_eq_hornTrack` (for `d₀ = γ` a `2`-cell,
  `hornFace1` is `hornTrack`) and `hornTrack_eq_iff_trackRelated` (the two forms of the
  criterion for the face `d₁` agree).
* Strict naturality under choice-preserving maps: `hornFace0_map`, …, `hornFace3_map`,
  `replaceFace3_map`, `trackOfFace3_map`.

Remark on `k = 3` and the shell output: `Shell.output` uses the horn of a total family
`ℕ → Simplex`, whose out-of-range values enter the chosen filler. `hornFace3 τ₀ τ₁ τ₂` uses the
horn with default `τ₂`, so it is the `Shell.output` of the shell with that default
(`hornFace3_simplex_eq_output`), not of `sphereShell` (default `τ₃`).
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan

namespace TrackCriterion

open NKan

variable (K : NKan)

/-! ### Tracks between parallel triangles -/

section Parallel

variable {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c}

/-- A track from `τ` to `σ` (parallel triangles): a tetrahedron with faces `reflPath2 q`,
`reflPath2 m`, `σ`, `τ`. -/
abbrev TriangleTrack (τ σ : K.Triangle p m q) :=
  K.Tetrahedron (K.reflPath2 q).toTriangle (K.reflPath2 m).toTriangle σ τ

/-- `τ` and `σ` are track-related: the class of their comparison `2`-cell is the identity track
of the middle edge. -/
def TrackRelated (τ σ : K.Triangle p m q) : Prop :=
  VerticalClasses.ofPath2 K (K.trianglePath2 τ σ) = VerticalClasses.identity K m

/-- From a `3`-cell contracting the comparison `2`-cell to a track, explicitly. -/
def triangleTrackOfPath3 {τ σ : K.Triangle p m q}
    (η : K.Path3 (K.trianglePath2 τ σ) (K.reflPath2 m)) : TriangleTrack K τ σ :=
  transportTetrahedron K (K.triangleComparisonTetrahedron τ σ) η

/-- From a track to a `3`-cell contracting the comparison `2`-cell, explicitly. -/
def path3OfTriangleTrack {τ σ : K.Triangle p m q} (T : TriangleTrack K τ σ) :
    K.Path3 (K.trianglePath2 τ σ) (K.reflPath2 m) :=
  K.tetrahedronPath3 (K.triangleComparisonTetrahedron τ σ) T

theorem nonempty_triangleTrack_iff_path3 (τ σ : K.Triangle p m q) :
    Nonempty (TriangleTrack K τ σ) ↔
      Nonempty (K.Path3 (K.trianglePath2 τ σ) (K.reflPath2 m)) :=
  ⟨fun ⟨T⟩ => ⟨path3OfTriangleTrack K T⟩, fun ⟨η⟩ => ⟨triangleTrackOfPath3 K η⟩⟩

theorem trackRelated_iff_path3 (τ σ : K.Triangle p m q) :
    TrackRelated K τ σ ↔ Nonempty (K.Path3 (K.trianglePath2 τ σ) (K.reflPath2 m)) :=
  VerticalClasses.equal_iff_path3 K _ _

theorem trackRelated_iff_triangleTrack (τ σ : K.Triangle p m q) :
    TrackRelated K τ σ ↔ Nonempty (TriangleTrack K τ σ) :=
  (trackRelated_iff_path3 K τ σ).trans (nonempty_triangleTrack_iff_path3 K τ σ).symm

/-- An Appendix B track (`NKan.IsTrack`, `m = 1`) between parallel triangles is exactly the
boundary of a `TriangleTrack`. -/
theorem isTrack_iff (τ σ : K.Triangle p m q) (T : K.Simplex 3) :
    IsTrack K.toSimplicialSet τ.simplex σ.simplex T ↔
      (K.face 2 0 T = (K.reflPath2 q).simplex ∧ K.face 2 1 T = (K.reflPath2 m).simplex ∧
        K.face 2 2 T = σ.simplex ∧ K.face 2 3 T = τ.simplex) := by
  constructor
  · rintro ⟨h3, h2, h⟩
    exact ⟨(h 0 (by omega)).trans (congrArg (K.degen 1 1) τ.face0),
      (h 1 (by omega)).trans (congrArg (K.degen 1 1) τ.face1), h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h3, h2, ?_⟩
    intro i hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl
    · exact h0.trans (congrArg (K.degen 1 1) τ.face0.symm)
    · exact h1.trans (congrArg (K.degen 1 1) τ.face1.symm)

theorem nonempty_triangleTrack_iff_isTrack (τ σ : K.Triangle p m q) :
    Nonempty (TriangleTrack K τ σ) ↔ ∃ T, IsTrack K.toSimplicialSet τ.simplex σ.simplex T := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.simplex, (isTrack_iff K τ σ _).2 ⟨T.face0, T.face1, T.face2, T.face3⟩⟩
  · rintro ⟨T, hT⟩
    obtain ⟨h0, h1, h2, h3⟩ := (isTrack_iff K τ σ T).1 hT
    exact ⟨⟨T, h0, h1, h2, h3⟩⟩

theorem trackRelated_iff_isTrack (τ σ : K.Triangle p m q) :
    TrackRelated K τ σ ↔ ∃ T, IsTrack K.toSimplicialSet τ.simplex σ.simplex T :=
  (trackRelated_iff_triangleTrack K τ σ).trans (nonempty_triangleTrack_iff_isTrack K τ σ)

/-- A triangle is track-related to itself. -/
theorem trackRelated_refl (τ : K.Triangle p m q) : TrackRelated K τ τ :=
  (trackRelated_iff_triangleTrack K τ τ).2 ⟨K.reflTriangleTetrahedron τ⟩

end Parallel

/-! ### The four horns of a boundary of four triangles -/

section Sphere

variable {v0 v1 v2 v3 : K.Obj}
  {p01 : K.PathSpace v0 v1} {p02 : K.PathSpace v0 v2} {p03 : K.PathSpace v0 v3}
  {p12 : K.PathSpace v1 v2} {p13 : K.PathSpace v1 v3} {p23 : K.PathSpace v2 v3}

variable {K} in
lemma face_face_lt (W : K.Simplex 3) {i k : ℕ} (h : i < k) (hk : k ≤ 3) :
    K.face 1 i (K.face 2 k W) = K.face 1 (k - 1) (K.face 2 i W) := by
  have e := K.face_face 1 W (i := i) (j := k - 1) (by omega) (by omega)
  rwa [show k - 1 + 1 = k by omega] at e

variable {K} in
lemma face_face_ge (W : K.Simplex 3) {i k : ℕ} (h : k ≤ i) (hi : i ≤ 2) :
    K.face 1 i (K.face 2 k W) = K.face 1 k (K.face 2 (i + 1) W) :=
  (K.face_face 1 W (i := k) (j := i) h hi).symm

/-- The horn of the faces `d₁, d₂, d₃` (missing `0`). -/
def horn0 (τ1 : K.Triangle p02 p03 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : Horn K.toSimplicialSet 2 0 where
  missing_le := by omega
  facet i _ := if i = 1 then τ1.simplex else if i = 2 then τ2.simplex else τ3.simplex
  compatibility := by
    intro i j hi hj hmi hmj hij
    have e : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using τ2.face1.trans τ1.face1.symm
    · simpa using τ3.face1.trans τ1.face2.symm
    · simpa using τ3.face2.trans τ2.face2.symm

/-- The horn of the faces `d₀, d₂, d₃` (missing `1`). -/
def horn1 (τ0 : K.Triangle p12 p13 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : Horn K.toSimplicialSet 2 1 where
  missing_le := by omega
  facet i _ := if i = 0 then τ0.simplex else if i = 2 then τ2.simplex else τ3.simplex
  compatibility := by
    intro i j hi hj hmi hmj hij
    have e : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using τ2.face0.trans τ0.face1.symm
    · simpa using τ3.face0.trans τ0.face2.symm
    · simpa using τ3.face2.trans τ2.face2.symm

/-- The horn of the faces `d₀, d₁, d₃` (missing `2`). -/
def horn2 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ3 : K.Triangle p01 p02 p12) : Horn K.toSimplicialSet 2 2 where
  missing_le := by omega
  facet i _ := if i = 0 then τ0.simplex else if i = 1 then τ1.simplex else τ3.simplex
  compatibility := by
    intro i j hi hj hmi hmj hij
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using τ1.face0.trans τ0.face0.symm
    · simpa using τ3.face0.trans τ0.face2.symm
    · simpa using τ3.face1.trans τ1.face2.symm

/-- The horn of the faces `d₀, d₁, d₂` (missing `3`). -/
def horn3 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ2 : K.Triangle p01 p03 p13) : Horn K.toSimplicialSet 2 3 where
  missing_le := by omega
  facet i _ := if i = 0 then τ0.simplex else if i = 1 then τ1.simplex else τ2.simplex
  compatibility := by
    intro i j hi hj hmi hmj hij
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using τ1.face0.trans τ0.face0.symm
    · simpa using τ2.face0.trans τ0.face1.symm
    · simpa using τ2.face1.trans τ1.face1.symm

section Specs

variable (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
  (τ2 : K.Triangle p01 p03 p13) (τ3 : K.Triangle p01 p02 p12)

lemma horn0_face1 : K.face 2 1 (K.fill (horn0 K τ1 τ2 τ3)) = τ1.simplex :=
  K.fill_spec (horn0 K τ1 τ2 τ3) (i := 1) (by omega) (by omega)
lemma horn0_face2 : K.face 2 2 (K.fill (horn0 K τ1 τ2 τ3)) = τ2.simplex :=
  K.fill_spec (horn0 K τ1 τ2 τ3) (i := 2) (by omega) (by omega)
lemma horn0_face3 : K.face 2 3 (K.fill (horn0 K τ1 τ2 τ3)) = τ3.simplex :=
  K.fill_spec (horn0 K τ1 τ2 τ3) (i := 3) (by omega) (by omega)

lemma horn1_face0 : K.face 2 0 (K.fill (horn1 K τ0 τ2 τ3)) = τ0.simplex :=
  K.fill_spec (horn1 K τ0 τ2 τ3) (i := 0) (by omega) (by omega)
lemma horn1_face2 : K.face 2 2 (K.fill (horn1 K τ0 τ2 τ3)) = τ2.simplex :=
  K.fill_spec (horn1 K τ0 τ2 τ3) (i := 2) (by omega) (by omega)
lemma horn1_face3 : K.face 2 3 (K.fill (horn1 K τ0 τ2 τ3)) = τ3.simplex :=
  K.fill_spec (horn1 K τ0 τ2 τ3) (i := 3) (by omega) (by omega)

lemma horn2_face0 : K.face 2 0 (K.fill (horn2 K τ0 τ1 τ3)) = τ0.simplex :=
  K.fill_spec (horn2 K τ0 τ1 τ3) (i := 0) (by omega) (by omega)
lemma horn2_face1 : K.face 2 1 (K.fill (horn2 K τ0 τ1 τ3)) = τ1.simplex :=
  K.fill_spec (horn2 K τ0 τ1 τ3) (i := 1) (by omega) (by omega)
lemma horn2_face3 : K.face 2 3 (K.fill (horn2 K τ0 τ1 τ3)) = τ3.simplex :=
  K.fill_spec (horn2 K τ0 τ1 τ3) (i := 3) (by omega) (by omega)

lemma horn3_face0 : K.face 2 0 (K.fill (horn3 K τ0 τ1 τ2)) = τ0.simplex :=
  K.fill_spec (horn3 K τ0 τ1 τ2) (i := 0) (by omega) (by omega)
lemma horn3_face1 : K.face 2 1 (K.fill (horn3 K τ0 τ1 τ2)) = τ1.simplex :=
  K.fill_spec (horn3 K τ0 τ1 τ2) (i := 1) (by omega) (by omega)
lemma horn3_face2 : K.face 2 2 (K.fill (horn3 K τ0 τ1 τ2)) = τ2.simplex :=
  K.fill_spec (horn3 K τ0 τ1 τ2) (i := 2) (by omega) (by omega)

end Specs

/-- **The triangle read off from `d₁, d₂, d₃`**: face `0` of the chosen filler of their horn. -/
def hornFace0 (τ1 : K.Triangle p02 p03 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : K.Triangle p12 p13 p23 where
  simplex := K.face 2 0 (K.fill (horn0 K τ1 τ2 τ3))
  face0 := by
    rw [face_face_ge _ (by omega) (by omega), horn0_face1]; exact τ1.face0
  face1 := by
    rw [face_face_ge _ (by omega) (by omega), horn0_face2]; exact τ2.face0
  face2 := by
    rw [face_face_ge _ (by omega) (by omega), horn0_face3]; exact τ3.face0

/-- **The triangle read off from `d₀, d₂, d₃`**: face `1` of the chosen filler of their horn. -/
def hornFace1 (τ0 : K.Triangle p12 p13 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : K.Triangle p02 p03 p23 where
  simplex := K.face 2 1 (K.fill (horn1 K τ0 τ2 τ3))
  face0 := by
    rw [face_face_lt _ (by omega) (by omega), horn1_face0]; exact τ0.face0
  face1 := by
    rw [face_face_ge _ (by omega) (by omega), horn1_face2]; exact τ2.face1
  face2 := by
    rw [face_face_ge _ (by omega) (by omega), horn1_face3]; exact τ3.face1

/-- **The triangle read off from `d₀, d₁, d₃`**: face `2` of the chosen filler of their horn. -/
def hornFace2 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ3 : K.Triangle p01 p02 p12) : K.Triangle p01 p03 p13 where
  simplex := K.face 2 2 (K.fill (horn2 K τ0 τ1 τ3))
  face0 := by
    rw [face_face_lt _ (by omega) (by omega), horn2_face0]; exact τ0.face1
  face1 := by
    rw [face_face_lt _ (by omega) (by omega), horn2_face1]; exact τ1.face1
  face2 := by
    rw [face_face_ge _ (by omega) (by omega), horn2_face3]; exact τ3.face2

/-- **The triangle read off from `d₀, d₁, d₂`**: face `3` of the chosen filler of their horn. -/
def hornFace3 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ2 : K.Triangle p01 p03 p13) : K.Triangle p01 p02 p12 where
  simplex := K.face 2 3 (K.fill (horn3 K τ0 τ1 τ2))
  face0 := by
    rw [face_face_lt _ (by omega) (by omega), horn3_face0]; exact τ0.face2
  face1 := by
    rw [face_face_lt _ (by omega) (by omega), horn3_face1]; exact τ1.face2
  face2 := by
    rw [face_face_lt _ (by omega) (by omega), horn3_face2]; exact τ2.face2

/-- The chosen filler of `horn0` is a tetrahedron with faces `hornFace0, τ₁, τ₂, τ₃`. -/
def hornTetrahedron0 (τ1 : K.Triangle p02 p03 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : K.Tetrahedron (hornFace0 K τ1 τ2 τ3) τ1 τ2 τ3 where
  simplex := K.fill (horn0 K τ1 τ2 τ3)
  face0 := rfl
  face1 := horn0_face1 K τ1 τ2 τ3
  face2 := horn0_face2 K τ1 τ2 τ3
  face3 := horn0_face3 K τ1 τ2 τ3

/-- The chosen filler of `horn1` is a tetrahedron with faces `τ₀, hornFace1, τ₂, τ₃`. -/
def hornTetrahedron1 (τ0 : K.Triangle p12 p13 p23) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : K.Tetrahedron τ0 (hornFace1 K τ0 τ2 τ3) τ2 τ3 where
  simplex := K.fill (horn1 K τ0 τ2 τ3)
  face0 := horn1_face0 K τ0 τ2 τ3
  face1 := rfl
  face2 := horn1_face2 K τ0 τ2 τ3
  face3 := horn1_face3 K τ0 τ2 τ3

/-- The chosen filler of `horn2` is a tetrahedron with faces `τ₀, τ₁, hornFace2, τ₃`. -/
def hornTetrahedron2 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ3 : K.Triangle p01 p02 p12) : K.Tetrahedron τ0 τ1 (hornFace2 K τ0 τ1 τ3) τ3 where
  simplex := K.fill (horn2 K τ0 τ1 τ3)
  face0 := horn2_face0 K τ0 τ1 τ3
  face1 := horn2_face1 K τ0 τ1 τ3
  face2 := rfl
  face3 := horn2_face3 K τ0 τ1 τ3

/-- The chosen filler of `horn3` is a tetrahedron with faces `τ₀, τ₁, τ₂, hornFace3`. -/
def hornTetrahedron3 (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
    (τ2 : K.Triangle p01 p03 p13) : K.Tetrahedron τ0 τ1 τ2 (hornFace3 K τ0 τ1 τ2) where
  simplex := K.fill (horn3 K τ0 τ1 τ2)
  face0 := horn3_face0 K τ0 τ1 τ2
  face1 := horn3_face1 K τ0 τ1 τ2
  face2 := horn3_face2 K τ0 τ1 τ2
  face3 := rfl

/-! ### The boundary as a fixed shell (Appendix B at `m = 1`) -/

variable (τ0 : K.Triangle p12 p13 p23) (τ1 : K.Triangle p02 p03 p23)
  (τ2 : K.Triangle p01 p03 p13) (τ3 : K.Triangle p01 p02 p12)

/-- The total family of faces of the boundary (default `τ₃` out of range). -/
def sphereFacet (i : ℕ) : K.Simplex 2 :=
  if i = 0 then τ0.simplex else if i = 1 then τ1.simplex else if i = 2 then τ2.simplex
  else τ3.simplex

/-- **Four compatible triangles are a compatible fixed shell** of dimension `3`. -/
def sphereShell : Shell K.toSimplicialSet 1 where
  facet := sphereFacet K τ0 τ1 τ2 τ3
  incidence := by
    intro i j hij hj
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [sphereFacet] using τ1.face0.trans τ0.face0.symm
    · simpa [sphereFacet] using τ2.face0.trans τ0.face1.symm
    · simpa [sphereFacet] using τ3.face0.trans τ0.face2.symm
    · simpa [sphereFacet] using τ2.face1.trans τ1.face1.symm
    · simpa [sphereFacet] using τ3.face1.trans τ1.face2.symm
    · simpa [sphereFacet] using τ3.face2.trans τ2.face2.symm

lemma sphereShell_facet_zero : (sphereShell K τ0 τ1 τ2 τ3).facet 0 = τ0.simplex := by
  simp [sphereShell, sphereFacet]
lemma sphereShell_facet_one : (sphereShell K τ0 τ1 τ2 τ3).facet 1 = τ1.simplex := by
  simp [sphereShell, sphereFacet]
lemma sphereShell_facet_two : (sphereShell K τ0 τ1 τ2 τ3).facet 2 = τ2.simplex := by
  simp [sphereShell, sphereFacet]
lemma sphereShell_facet_three : (sphereShell K τ0 τ1 τ2 τ3).facet 3 = τ3.simplex := by
  simp [sphereShell, sphereFacet]

/-- A tetrahedron with the four prescribed faces is exactly a filler of the shell. -/
theorem nonempty_tetrahedron_iff_filler :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ ∃ v, (sphereShell K τ0 τ1 τ2 τ3).IsFiller v := by
  constructor
  · rintro ⟨ω⟩
    refine ⟨ω.simplex, ?_⟩
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl | rfl
    · exact ω.face0.trans (sphereShell_facet_zero K τ0 τ1 τ2 τ3).symm
    · exact ω.face1.trans (sphereShell_facet_one K τ0 τ1 τ2 τ3).symm
    · exact ω.face2.trans (sphereShell_facet_two K τ0 τ1 τ2 τ3).symm
    · exact ω.face3.trans (sphereShell_facet_three K τ0 τ1 τ2 τ3).symm
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, (hv 0 (by omega)).trans (sphereShell_facet_zero K τ0 τ1 τ2 τ3),
      (hv 1 (by omega)).trans (sphereShell_facet_one K τ0 τ1 τ2 τ3),
      (hv 2 (by omega)).trans (sphereShell_facet_two K τ0 τ1 τ2 τ3),
      (hv 3 (by omega)).trans (sphereShell_facet_three K τ0 τ1 τ2 τ3)⟩⟩

/-- `hornFace0` is the Appendix B output face of the shell at index `0`. -/
lemma hornFace0_simplex_eq_output :
    (hornFace0 K τ1 τ2 τ3).simplex =
      Shell.output K (sphereShell K τ0 τ1 τ2 τ3) 0 (by omega) :=
  congrArg (fun Λ => K.face 2 0 (K.fill Λ)) (horn_ext (Λ := horn0 K τ1 τ2 τ3)
    (Λ' := (sphereShell K τ0 τ1 τ2 τ3).horn 0 (by omega)) fun i hi => by
      simp [horn0, Shell.horn, sphereShell, sphereFacet, hi])

/-- `hornFace1` is the Appendix B output face of the shell at index `1`. -/
lemma hornFace1_simplex_eq_output :
    (hornFace1 K τ0 τ2 τ3).simplex =
      Shell.output K (sphereShell K τ0 τ1 τ2 τ3) 1 (by omega) :=
  congrArg (fun Λ => K.face 2 1 (K.fill Λ)) (horn_ext (Λ := horn1 K τ0 τ2 τ3)
    (Λ' := (sphereShell K τ0 τ1 τ2 τ3).horn 1 (by omega)) fun i hi => by
      simp [horn1, Shell.horn, sphereShell, sphereFacet, hi])

/-- `hornFace2` is the Appendix B output face of the shell at index `2`. -/
lemma hornFace2_simplex_eq_output :
    (hornFace2 K τ0 τ1 τ3).simplex =
      Shell.output K (sphereShell K τ0 τ1 τ2 τ3) 2 (by omega) :=
  congrArg (fun Λ => K.face 2 2 (K.fill Λ)) (horn_ext (Λ := horn2 K τ0 τ1 τ3)
    (Λ' := (sphereShell K τ0 τ1 τ2 τ3).horn 2 (by omega)) fun i hi => by
      simp [horn2, Shell.horn, sphereShell, sphereFacet, hi])

/-- `hornFace3` is the Appendix B output face at index `3` of the same shell with default `τ₂`
out of range. -/
lemma hornFace3_simplex_eq_output :
    (hornFace3 K τ0 τ1 τ2).simplex =
      Shell.output K ((sphereShell K τ0 τ1 τ2 τ3).withDefault τ2.simplex) 3 (by omega) :=
  congrArg (fun Λ => K.face 2 3 (K.fill Λ)) (horn_ext (Λ := horn3 K τ0 τ1 τ2)
    (Λ' := ((sphereShell K τ0 τ1 τ2 τ3).withDefault τ2.simplex).horn 3 (by omega)) fun i hi => by
      by_cases h : i ≤ 3
      · have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases e with rfl | rfl | rfl <;>
          simp [horn3, Shell.horn, Shell.withDefault, sphereShell, sphereFacet]
      · simp [horn3, Shell.horn, Shell.withDefault, sphereShell, sphereFacet,
          show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬ i ≤ 3 from h])

/-! ### The criterion at the faces `0, 1, 2`: Appendix B at `m = 1` -/

/-- **General track criterion, omitted face `0`.** -/
theorem nonempty_tetrahedron_iff_face0 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ TrackRelated K τ0 (hornFace0 K τ1 τ2 τ3) := by
  have h := Shell.fillable_iff (sphereShell K τ0 τ1 τ2 τ3) (k := 0) (by omega)
  rw [← hornFace0_simplex_eq_output K τ0 τ1 τ2 τ3, sphereShell_facet_zero] at h
  exact (nonempty_tetrahedron_iff_filler K τ0 τ1 τ2 τ3).trans
    (h.trans (trackRelated_iff_isTrack K τ0 (hornFace0 K τ1 τ2 τ3)).symm)

/-- **General track criterion, omitted face `1`.** -/
theorem nonempty_tetrahedron_iff_face1 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ TrackRelated K τ1 (hornFace1 K τ0 τ2 τ3) := by
  have h := Shell.fillable_iff (sphereShell K τ0 τ1 τ2 τ3) (k := 1) (by omega)
  rw [← hornFace1_simplex_eq_output K τ0 τ1 τ2 τ3, sphereShell_facet_one] at h
  exact (nonempty_tetrahedron_iff_filler K τ0 τ1 τ2 τ3).trans
    (h.trans (trackRelated_iff_isTrack K τ1 (hornFace1 K τ0 τ2 τ3)).symm)

/-- **General track criterion, omitted face `2`.** -/
theorem nonempty_tetrahedron_iff_face2 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ TrackRelated K τ2 (hornFace2 K τ0 τ1 τ3) := by
  have h := Shell.fillable_iff (sphereShell K τ0 τ1 τ2 τ3) (k := 2) (by omega)
  rw [← hornFace2_simplex_eq_output K τ0 τ1 τ2 τ3, sphereShell_facet_two] at h
  exact (nonempty_tetrahedron_iff_filler K τ0 τ1 τ2 τ3).trans
    (h.trans (trackRelated_iff_isTrack K τ2 (hornFace2 K τ0 τ1 τ3)).symm)

/-! ### The criterion at the last face: two explicit `4`-horns -/

section Last

variable {τ0 τ1 τ2 τ3} {σ : K.Triangle p01 p02 p12}

/-- The `4`-horn (missing `3`) with faces the duplicated-middle tetrahedra of `τ₀` and `τ₁`, a
tetrahedron `ω` with last face `σ`, and a track `T : τ₃ ⇒ σ`. -/
def replaceFace3Horn (ω : K.Tetrahedron τ0 τ1 τ2 σ) (T : TriangleTrack K τ3 σ) :
    Horn K.toSimplicialSet 3 3 where
  missing_le := by omega
  facet i _ := if i = 0 then (duplicatedMiddle K τ0).simplex
    else if i = 1 then (duplicatedMiddle K τ1).simplex
    else if i = 2 then ω.simplex else T.simplex
  compatibility := by
    let A := duplicatedMiddle K τ0
    let B := duplicatedMiddle K τ1
    intro i j hi hj hmi hmj hij
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using B.face0.trans A.face0.symm
    · simpa using ω.face0.trans A.face1.symm
    · simpa using T.face0.trans A.face3.symm
    · simpa using ω.face1.trans B.face1.symm
    · simpa using T.face1.trans B.face3.symm
    · simpa using T.face2.trans ω.face3.symm

/-- **Moving a tetrahedron along a track of its last face.** A tetrahedron with faces
`τ₀, τ₁, τ₂, σ` and a track `τ₃ ⇒ σ` give a tetrahedron with faces `τ₀, τ₁, τ₂, τ₃`. -/
def replaceFace3 (ω : K.Tetrahedron τ0 τ1 τ2 σ) (T : TriangleTrack K τ3 σ) :
    K.Tetrahedron τ0 τ1 τ2 τ3 where
  simplex := K.face 3 3 (K.fill (replaceFace3Horn K ω T))
  face0 :=
    (K.face_face 2 _ (i := 0) (j := 2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2)
        (K.fill_spec (replaceFace3Horn K ω T) (i := 0) (by omega) (by omega))).trans
        (duplicatedMiddle K τ0).face2)
  face1 :=
    (K.face_face 2 _ (i := 1) (j := 2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2)
        (K.fill_spec (replaceFace3Horn K ω T) (i := 1) (by omega) (by omega))).trans
        (duplicatedMiddle K τ1).face2)
  face2 :=
    (K.face_face 2 _ (i := 2) (j := 2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2)
        (K.fill_spec (replaceFace3Horn K ω T) (i := 2) (by omega) (by omega))).trans ω.face2)
  face3 :=
    (K.face_face 2 _ (i := 3) (j := 3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 3)
        (K.fill_spec (replaceFace3Horn K ω T) (i := 4) (by omega) (by omega))).trans T.face3)

/-- The `4`-horn (missing `4`) with faces the duplicated-middle tetrahedra of `τ₀` and `τ₁` and
two tetrahedra that differ only in the last face. -/
def trackOfFace3Horn (ω : K.Tetrahedron τ0 τ1 τ2 σ) (v : K.Tetrahedron τ0 τ1 τ2 τ3) :
    Horn K.toSimplicialSet 3 4 where
  missing_le := by omega
  facet i _ := if i = 0 then (duplicatedMiddle K τ0).simplex
    else if i = 1 then (duplicatedMiddle K τ1).simplex
    else if i = 2 then ω.simplex else v.simplex
  compatibility := by
    let A := duplicatedMiddle K τ0
    let B := duplicatedMiddle K τ1
    intro i j hi hj hmi hmj hij
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using B.face0.trans A.face0.symm
    · simpa using ω.face0.trans A.face1.symm
    · simpa using v.face0.trans A.face2.symm
    · simpa using ω.face1.trans B.face1.symm
    · simpa using v.face1.trans B.face2.symm
    · simpa using v.face2.trans ω.face2.symm

/-- **Two tetrahedra that differ in the last face give a track** between their last faces. -/
def trackOfFace3 (ω : K.Tetrahedron τ0 τ1 τ2 σ) (v : K.Tetrahedron τ0 τ1 τ2 τ3) :
    TriangleTrack K τ3 σ where
  simplex := K.face 3 4 (K.fill (trackOfFace3Horn K ω v))
  face0 :=
    (K.face_face 2 _ (i := 0) (j := 3) (by omega) (by omega)).trans
      ((congrArg (K.face 2 3)
        (K.fill_spec (trackOfFace3Horn K ω v) (i := 0) (by omega) (by omega))).trans
        (duplicatedMiddle K τ0).face3)
  face1 :=
    (K.face_face 2 _ (i := 1) (j := 3) (by omega) (by omega)).trans
      ((congrArg (K.face 2 3)
        (K.fill_spec (trackOfFace3Horn K ω v) (i := 1) (by omega) (by omega))).trans
        (duplicatedMiddle K τ1).face3)
  face2 :=
    (K.face_face 2 _ (i := 2) (j := 3) (by omega) (by omega)).trans
      ((congrArg (K.face 2 3)
        (K.fill_spec (trackOfFace3Horn K ω v) (i := 2) (by omega) (by omega))).trans ω.face3)
  face3 :=
    (K.face_face 2 _ (i := 3) (j := 3) (by omega) (by omega)).trans
      ((congrArg (K.face 2 3)
        (K.fill_spec (trackOfFace3Horn K ω v) (i := 3) (by omega) (by omega))).trans v.face3)

/-- Against any reference tetrahedron with last face `σ`: a tetrahedron with last face `τ₃`
exists iff `τ₃` is track-related to `σ`. -/
theorem nonempty_tetrahedron_iff_trackRelated_last (ω : K.Tetrahedron τ0 τ1 τ2 σ) :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ TrackRelated K τ3 σ :=
  (Iff.intro (fun ⟨v⟩ => ⟨trackOfFace3 K ω v⟩) (fun ⟨T⟩ => ⟨replaceFace3 K ω T⟩)).trans
    (trackRelated_iff_triangleTrack K τ3 σ).symm

end Last

/-- **General track criterion, omitted face `3`.** -/
theorem nonempty_tetrahedron_iff_face3 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔ TrackRelated K τ3 (hornFace3 K τ0 τ1 τ2) :=
  nonempty_tetrahedron_iff_trackRelated_last K (hornTetrahedron3 K τ0 τ1 τ2)

/-! ### `Path3` forms and the symmetric form -/

theorem nonempty_tetrahedron_iff_face0_path3 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔
      Nonempty (K.Path3 (K.trianglePath2 τ0 (hornFace0 K τ1 τ2 τ3)) (K.reflPath2 p13)) :=
  (nonempty_tetrahedron_iff_face0 K τ0 τ1 τ2 τ3).trans (trackRelated_iff_path3 K _ _)

theorem nonempty_tetrahedron_iff_face1_path3 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔
      Nonempty (K.Path3 (K.trianglePath2 τ1 (hornFace1 K τ0 τ2 τ3)) (K.reflPath2 p03)) :=
  (nonempty_tetrahedron_iff_face1 K τ0 τ1 τ2 τ3).trans (trackRelated_iff_path3 K _ _)

theorem nonempty_tetrahedron_iff_face2_path3 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔
      Nonempty (K.Path3 (K.trianglePath2 τ2 (hornFace2 K τ0 τ1 τ3)) (K.reflPath2 p03)) :=
  (nonempty_tetrahedron_iff_face2 K τ0 τ1 τ2 τ3).trans (trackRelated_iff_path3 K _ _)

theorem nonempty_tetrahedron_iff_face3_path3 :
    Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3) ↔
      Nonempty (K.Path3 (K.trianglePath2 τ3 (hornFace3 K τ0 τ1 τ2)) (K.reflPath2 p02)) :=
  (nonempty_tetrahedron_iff_face3 K τ0 τ1 τ2 τ3).trans (trackRelated_iff_path3 K _ _)

/-- **The track criterion, symmetric in the four faces.** For four arbitrary compatible
triangles, the following are equivalent: a filling tetrahedron exists; `τ₀` is track-related to
the triangle read off from `τ₁, τ₂, τ₃`; `τ₁` to the one read off from `τ₀, τ₂, τ₃`; `τ₂` to the
one read off from `τ₀, τ₁, τ₃`; `τ₃` to the one read off from `τ₀, τ₁, τ₂`. -/
theorem track_criterion_tfae :
    List.TFAE [Nonempty (K.Tetrahedron τ0 τ1 τ2 τ3),
      TrackRelated K τ0 (hornFace0 K τ1 τ2 τ3),
      TrackRelated K τ1 (hornFace1 K τ0 τ2 τ3),
      TrackRelated K τ2 (hornFace2 K τ0 τ1 τ3),
      TrackRelated K τ3 (hornFace3 K τ0 τ1 τ2)] := by
  tfae_have 1 ↔ 2 := nonempty_tetrahedron_iff_face0 K τ0 τ1 τ2 τ3
  tfae_have 1 ↔ 3 := nonempty_tetrahedron_iff_face1 K τ0 τ1 τ2 τ3
  tfae_have 1 ↔ 4 := nonempty_tetrahedron_iff_face2 K τ0 τ1 τ2 τ3
  tfae_have 1 ↔ 5 := nonempty_tetrahedron_iff_face3 K τ0 τ1 τ2 τ3
  tfae_finish

/-- The first-vertex track of `Shell.fillable_iff_last` (Appendix B at the last index) exists iff
the last-vertex condition of `nonempty_tetrahedron_iff_face3` holds. -/
theorem exists_firstTrack_iff_face3 :
    (∃ T, IsFirstTrack K.toSimplicialSet τ3.simplex
        (Shell.output K (sphereShell K τ0 τ1 τ2 τ3) 3 (by omega)) T) ↔
      TrackRelated K τ3 (hornFace3 K τ0 τ1 τ2) := by
  have h := Shell.fillable_iff_last (sphereShell K τ0 τ1 τ2 τ3)
  rw [sphereShell_facet_three] at h
  exact h.symm.trans ((nonempty_tetrahedron_iff_filler K τ0 τ1 τ2 τ3).symm.trans
    (nonempty_tetrahedron_iff_face3 K τ0 τ1 τ2 τ3))

end Sphere

/-! ### Compatibility with the criterion of `Tracks.lean` -/

section Compat

variable {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}

/-- When `d₀ = γ` is a `2`-cell, the triangle read off from `d₀, d₂, d₃` is the horn track of
`Tracks.lean`. -/
lemma hornFace1_simplex_eq_hornTrack (γ : K.Path2 p12 p13) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) :
    (hornFace1 K γ.toTriangle τ2 τ3).simplex = (hornTrack K γ τ2 τ3).simplex :=
  congrArg (fun Λ => K.face 2 1 (K.fill Λ)) (horn_ext (Λ := horn1 K γ.toTriangle τ2 τ3)
    (Λ' := outerHorn K γ τ2 τ3) fun i hi => by
      simp only [horn1, outerHorn]
      split_ifs <;> rfl)

/-- The two forms of the criterion for the face `d₁` agree: the track of `β` equals the horn track
iff `β` is track-related (as a triangle) to the triangle read off from the other three faces. -/
theorem hornTrack_eq_iff_trackRelated (γ : K.Path2 p12 p13) (β : K.Path2 p02 p03)
    (τ2 : K.Triangle p01 p03 p13) (τ3 : K.Triangle p01 p02 p12) :
    VerticalClasses.ofPath2 K (hornTrack K γ τ2 τ3) = VerticalClasses.ofPath2 K β ↔
      TrackRelated K β.toTriangle (hornFace1 K γ.toTriangle τ2 τ3) :=
  (nonempty_tetrahedron_iff_hornTrack K).symm.trans
    (nonempty_tetrahedron_iff_face1 K γ.toTriangle β.toTriangle τ2 τ3)

end Compat

/-! ### Strict naturality -/

section Naturality

variable {K} {L : NKan} (F : NKan.Hom K L)
  {v0 v1 v2 v3 : K.Obj}
  {p01 : K.PathSpace v0 v1} {p02 : K.PathSpace v0 v2} {p03 : K.PathSpace v0 v3}
  {p12 : K.PathSpace v1 v2} {p13 : K.PathSpace v1 v3} {p23 : K.PathSpace v2 v3}
  {w0 w1 w2 w3 : L.Obj}
  {q01 : L.PathSpace w0 w1} {q02 : L.PathSpace w0 w2} {q03 : L.PathSpace w0 w3}
  {q12 : L.PathSpace w1 w2} {q13 : L.PathSpace w1 w3} {q23 : L.PathSpace w2 w3}
  {τ0 : K.Triangle p12 p13 p23} {τ1 : K.Triangle p02 p03 p23}
  {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
  {τ0' : L.Triangle q12 q13 q23} {τ1' : L.Triangle q02 q03 q23}
  {τ2' : L.Triangle q01 q03 q13} {τ3' : L.Triangle q01 q02 q12}

lemma hornFace0_map (h1 : τ1'.simplex = F.map 2 τ1.simplex)
    (h2 : τ2'.simplex = F.map 2 τ2.simplex) (h3 : τ3'.simplex = F.map 2 τ3.simplex) :
    (hornFace0 L τ1' τ2' τ3').simplex = F.map 2 (hornFace0 K τ1 τ2 τ3).simplex := by
  dsimp only [hornFace0]
  rw [F.map_face 2 0 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, horn0]
  split_ifs
  · exact h1
  · exact h2
  · exact h3

lemma hornFace1_map (h0 : τ0'.simplex = F.map 2 τ0.simplex)
    (h2 : τ2'.simplex = F.map 2 τ2.simplex) (h3 : τ3'.simplex = F.map 2 τ3.simplex) :
    (hornFace1 L τ0' τ2' τ3').simplex = F.map 2 (hornFace1 K τ0 τ2 τ3).simplex := by
  dsimp only [hornFace1]
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, horn1]
  split_ifs
  · exact h0
  · exact h2
  · exact h3

lemma hornFace2_map (h0 : τ0'.simplex = F.map 2 τ0.simplex)
    (h1 : τ1'.simplex = F.map 2 τ1.simplex) (h3 : τ3'.simplex = F.map 2 τ3.simplex) :
    (hornFace2 L τ0' τ1' τ3').simplex = F.map 2 (hornFace2 K τ0 τ1 τ3).simplex := by
  dsimp only [hornFace2]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, horn2]
  split_ifs
  · exact h0
  · exact h1
  · exact h3

lemma hornFace3_map (h0 : τ0'.simplex = F.map 2 τ0.simplex)
    (h1 : τ1'.simplex = F.map 2 τ1.simplex) (h2 : τ2'.simplex = F.map 2 τ2.simplex) :
    (hornFace3 L τ0' τ1' τ2').simplex = F.map 2 (hornFace3 K τ0 τ1 τ2).simplex := by
  dsimp only [hornFace3]
  rw [F.map_face 2 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, horn3]
  split_ifs
  · exact h0
  · exact h1
  · exact h2

variable {σ : K.Triangle p01 p02 p12} {σ' : L.Triangle q01 q02 q12}

/-- Strict naturality of `replaceFace3`. -/
lemma replaceFace3_map (ω : K.Tetrahedron τ0 τ1 τ2 σ) (T : TriangleTrack K τ3 σ)
    (ω' : L.Tetrahedron τ0' τ1' τ2' σ') (T' : TriangleTrack L τ3' σ')
    (h0 : τ0'.simplex = F.map 2 τ0.simplex) (h1 : τ1'.simplex = F.map 2 τ1.simplex)
    (hω : ω'.simplex = F.map 3 ω.simplex) (hT : T'.simplex = F.map 3 T.simplex) :
    (replaceFace3 L ω' T').simplex = F.map 3 (replaceFace3 K ω T).simplex := by
  dsimp only [replaceFace3]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, replaceFace3Horn]
  split_ifs
  · exact F.duplicatedMiddle_map _ _ h0
  · exact F.duplicatedMiddle_map _ _ h1
  · exact hω
  · exact hT

/-- Strict naturality of `trackOfFace3`. -/
lemma trackOfFace3_map (ω : K.Tetrahedron τ0 τ1 τ2 σ) (v : K.Tetrahedron τ0 τ1 τ2 τ3)
    (ω' : L.Tetrahedron τ0' τ1' τ2' σ') (v' : L.Tetrahedron τ0' τ1' τ2' τ3')
    (h0 : τ0'.simplex = F.map 2 τ0.simplex) (h1 : τ1'.simplex = F.map 2 τ1.simplex)
    (hω : ω'.simplex = F.map 3 ω.simplex) (hv : v'.simplex = F.map 3 v.simplex) :
    (trackOfFace3 L ω' v').simplex = F.map 3 (trackOfFace3 K ω v).simplex := by
  dsimp only [trackOfFace3]
  rw [F.map_face 3 4 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, trackOfFace3Horn]
  split_ifs
  · exact F.duplicatedMiddle_map _ _ h0
  · exact F.duplicatedMiddle_map _ _ h1
  · exact hω
  · exact hv

end Naturality

end TrackCriterion

end NaturalCoherence
