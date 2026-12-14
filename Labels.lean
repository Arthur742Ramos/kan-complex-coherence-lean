module

public import NaturalCoherence.GNerveGauge

@[expose] public section

namespace NaturalCoherence.GAKan
open Cocycle2A
variable {A : Type} [AddCommGroup A]

theorem labels (w x y z : A) :
    (∃ c : Cocycle2A.C A 4, c.val 1 2 3 = w ∧ c.val 0 2 3 = x ∧
      c.val 0 1 3 = y ∧ c.val 0 1 2 = z) ↔ w - x + y - z = 0 := by
  constructor
  · rintro ⟨c,rfl,rfl,rfl,rfl⟩
    exact c.cocycle 0 1 2 3
  · intro h
    let b : Fin 4 → Fin 4 → A := ![![0,0,0,0],![0,0,z,y],![0,-z,0,x],![0,-y,-x,0]]
    have skew : ∀ i j, b j i = -b i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [b]
    have diag : ∀ i, b i i = 0 := by intro i; fin_cases i <;> rfl
    refine ⟨ofCochain b skew diag,?_,?_,?_,?_⟩
    · change x - y + z = w
      calc
        _ = (x - y + z) + (w - x + y - z) := by rw [h,add_zero]
        _ = _ := by abel
    · change x - 0 + 0 = x; simp
    · change y - 0 + 0 = y; simp
    · change z - 0 + 0 = z; simp

namespace Example
theorem formula (g h k : ℤ) :
    lab b (K.associatorPath2 (edge g) (edge h) (edge k)).simplex = 2*g*h*k := by
  rw [lab_associatorPath2,gv_edge,gv_edge,gv_edge]
  change h*k^2 - (g+h)*k^2 + g*(h+k)^2 - g*h^2 = _
  ring
theorem bothThree :
    gv b (K.compPath (K.compPath (edge 1) (edge 1)) (edge 1)).simplex = Multiplicative.ofAdd 3 ∧
    gv b (K.compPath (edge 1) (K.compPath (edge 1) (edge 1))).simplex = Multiplicative.ofAdd 3 := by
  constructor <;> rw [gv_compPath,gv_compPath,gv_edge] <;> rfl
end Example
end NaturalCoherence.GAKan
