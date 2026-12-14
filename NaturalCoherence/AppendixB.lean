module

public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section


/-! The two fixed-shell maps of Appendix B. The arguments can be any tetrahedra
with the indicated faces, independently of the construction of the back triangles.
All operations below use the native chosen fillers. -/

open HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.AppendixB

/-- Row 3 with face zero missing. Generalizes tetrahedronFace0Path3
by accepting the actual comparison of the middle faces in slot 1. -/
def compareFront (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ₁ γ₂ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    (κ : K.Path3 α β)
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ₁.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ₂.toTriangle β.toTriangle τ2 τ3) :
    K.Path3 γ₁ γ₂ := by
  let ε := κ.toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  let Λ : Horn K.toSimplicialSet 3 0 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h1 : i = 1 then ε.simplex
        else if h2 : i = 2 then ω₂.simplex
        else if h3 : i = 3 then ω₁.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h12 | hrest
        · rcases h12 with ⟨rfl, rfl⟩
          simpa using ω₂.face1.trans ε.face1.symm
        · rcases hrest with h13 | hrest
          · rcases h13 with ⟨rfl, rfl⟩
            simpa using ω₁.face1.trans ε.face2.symm
          · rcases hrest with h14 | hrest
            · rcases h14 with ⟨rfl, rfl⟩
              simpa using ρ.face1.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans ω₁.face3.symm }
  refine
    { simplex := K.face 3 0 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h1 : K.face 3 1 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 1 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h1]
      _ = (K.reflPath2 (K.reflPath c)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 0 ω₂.simplex := by rw [h2]
      _ = γ₂.simplex := ω₂.face0
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 0 ω₁.simplex := by rw [h3]
      _ = γ₁.simplex := ω₁.face0
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 3) (by omega) (by omega))
      _ = K.face 2 0 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p12).simplex := ρ.face0

section
variable {K : KanComplex} {a b c : K.Obj}
  {p : K.PathSpace a b} {t : K.PathSpace b c} {x y : K.PathSpace a c}
  {I O : K.Triangle p x t} {T : K.Triangle p y t}
  {F : K.Path2 t t} {Θ : K.Path2 x x} {Ps Pl : K.Path2 x y}
  (S : K.Tetrahedron F.toTriangle (K.reflPath2 x).toTriangle O I)
  (Γ : K.Tetrahedron (K.reflPath2 t).toTriangle Θ.toTriangle O I)
  (Ys : K.Tetrahedron (K.reflPath2 t).toTriangle Ps.toTriangle T O)
  (Yl : K.Tetrahedron (K.reflPath2 t).toTriangle Pl.toTriangle T I)

/-- Rows 1, 2, 3 with omitted faces 1, 4, 0. -/
def frontOfPentagon (π : K.Path3 Ps Pl) : K.Path3 F (K.reflPath2 t) :=
  let σ₁ := K.tetrahedronComparisonTetrahedron Yl Ys Γ
  let σ₂ := K.tetrahedronFace3Path3 π (K.reflPath3 Ps).toTetrahedron σ₁
  compareFront K σ₂ S Γ

/-- Rows 1, 3, 2 with omitted faces 1, 1, 3. -/
def pentagonOfFront (Ω : K.Path3 F (K.reflPath2 t)) : K.Path3 Ps Pl :=
  let σ₁ := K.tetrahedronComparisonTetrahedron Yl Ys Γ
  let σ₂ := K.tetrahedronFrontPath3 Ω S Γ
  K.tetrahedronFace2Path3 σ₂ (K.reflPath3 Ps).toTetrahedron σ₁

include S Γ Ys Yl in
theorem fixedShells_iff :
    Nonempty (K.Path3 Ps Pl) ↔ Nonempty (K.Path3 F (K.reflPath2 t)) :=
  ⟨Nonempty.map (frontOfPentagon S Γ Ys Yl), Nonempty.map (pentagonOfFront S Γ Ys Yl)⟩
end

/-- Both auxiliary shells exist without either front seed. -/
def fixedShells (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :=
  (K.pentagonRightBoundaryCoreTetrahedron p q r s, K.pentagonStep123BoundaryCoreTetrahedron p q r s)

end NaturalCoherence.AppendixB
