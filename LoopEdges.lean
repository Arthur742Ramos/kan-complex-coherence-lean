module

public import CorePi

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.TensorTest
open QuasiCore CorePi
noncomputable section
universe u
variable {K : SSet.{u}} {x y : K _⦋0⦌} {p q : (LMap K x y) _⦋0⦌}
abbrev evalEdge (p : (LMap K x y) _⦋0⦌) := lmapZeroEquivEdge x y p
def triangle (f : (LMap K x y).Edge p q) :
    Edge.CompStruct (evalEdge p) (Edge.id y) (evalEdge q) := by
  let s : K _⦋2⦌ := f.edge.val
  refine ⟨s,?_,?_,?_⟩
  · refine Eq.trans ?_ (congrArg Subtype.val f.src_eq)
    change K.map (SimplexCategory.δ 2).op s = K.map (shiftHom (SimplexCategory.δ (n := 0) 1)).op s
    rw [shiftHom_δ]; rfl
  · refine f.edge.property.2.trans ?_
    change K.map _ _ = K.map (SimplexCategory.σ 0).op _
    rw [toZero_eq (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  · refine Eq.trans ?_ (congrArg Subtype.val f.tgt_eq)
    change K.map (SimplexCategory.δ 1).op s = K.map (shiftHom (SimplexCategory.δ (n := 0) 0)).op s
    rw [shiftHom_δ]; rfl

def ofTriangle (t : Edge.CompStruct (evalEdge p) (Edge.id y) (evalEdge q)) :
    (LMap K x y).Edge p q := by
  refine ⟨⟨t.simplex,?_,?_⟩,?_,?_⟩
  · change K.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t.simplex = x
    have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
      ext i; fin_cases i; rfl
    rw [e,op_comp,Functor.map_comp,types_comp_apply]
    exact (congrArg (K.δ 1) t.d₂).trans (evalEdge p).src_eq
  · erw [toZero_eq (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
    exact t.d₀
  · apply Subtype.ext
    change K.map (shiftHom (SimplexCategory.δ (n := 0) 1)).op t.simplex = _
    rw [shiftHom_δ]; exact t.d₂
  · apply Subtype.ext
    change K.map (shiftHom (SimplexCategory.δ (n := 0) 0)).op t.simplex = _
    rw [shiftHom_δ]; exact t.d₁
end
end NaturalCoherence.TensorTest

