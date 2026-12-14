module

public import Fan

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

def corner (i : Fin 3) := (StdSimplex.single i : D 2)

lemma e0 (i : Fin 3) : edge i 0 = corner (i.succAbove 1) := by
  change StdSimplex.map i.succAbove (prismPt 0 (.single 0)) = _
  rw [prismPt_zero,StdSimplex.map_single,StdSimplex.map_single];rfl
lemma e1 (i : Fin 3) : edge i 1 = corner (i.succAbove 0) := by
  change StdSimplex.map i.succAbove (prismPt 1 (.single 0)) = _
  rw [prismPt_one,StdSimplex.map_single];rfl

lemma edgeCont (i : Fin 3) : Continuous (edge i) :=
  (StdSimplex.continuous_map ℝ i.succAbove).comp ((contStick 1).comp
    (show Continuous (fun s : I => fun _ : Fin 1 => s) by fun_prop))

def straight : Path (corner 2) (corner 0) :=
  ⟨⟨edge 1,edgeCont _⟩,e0 _,e1 _⟩
def first : Path (corner 2) (corner 1) :=
  ⟨⟨edge 0,edgeCont _⟩,e0 _,e1 _⟩
def second : Path (corner 1) (corner 0) :=
  ⟨⟨edge 2,edgeCont _⟩,e0 _,e1 _⟩

def deform : straight.Homotopy (first.trans second) where
  toFun z := convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1 (unitInterval.nonneg _)
    (unitInterval.nonneg _) (by simp) (straight z.2) ((first.trans second) z.2)
  continuous_toFun := by
    apply continuous_into
    intro i
    simp only [StdSimplex.weights_convexCombPair,Finsupp.coe_add,
      Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply]
    exact (((show Continuous (fun z : I × I => unitInterval.symm z.1) from by fun_prop).subtype_val).smul ((continuous_w i).comp (straight.continuous.comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).smul ((continuous_w i).comp ((first.trans second).continuous.comp continuous_snd)))
  map_zero_left := by intro t; simp
  map_one_left := by intro t; simp
  prop' := by
    rintro a t (h|h)
    · change t = 0 at h; subst t; simp
    · change t = 1 at h; subst t; simp

lemma same (s : I) {t : I} (h : t = 0 ∨ t = 1) :
    deform (s,t) = straight t := by
  rcases h with rfl|rfl <;> simp
end
end NaturalCoherence.Stick
