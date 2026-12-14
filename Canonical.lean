module

public import Comparison

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

open SplitClasses
variable {U : TopCat.{0}} {y : U}

def post (f : T ⟶ U) (e : f x = y) (p : Ω^ (Fin (n+1)) T x) : Ω^ (Fin (n+1)) U y :=
  ⟨f.hom.comp p.val,fun t ht => (congrArg f (p.property t ht)).trans e⟩

def induced (f : T ⟶ U) (e : f x = y) (n : ℕ) :
    π_ (n+1) T x → π_ (n+1) U y :=
  Quotient.map (post f e) (by
    rintro p q ⟨H⟩
    exact ⟨{ toFun := fun z => f (H z)
             continuous_toFun := f.hom.continuous.comp H.continuous
             map_zero_left := fun t => congrArg f (H.apply_zero t)
             map_one_left := fun t => congrArg f (H.apply_one t)
             prop' := fun a t ht => congrArg f (H.prop a t ht) }⟩)

lemma pt_map (f : T ⟶ U) (e : f x = y) : (toSSet.map f).app _ (pt x) = pt y := by
  subst y
  rfl

theorem natural (f : T ⟶ U) (e : f x = y) (α : H x (n+1)) :
    induced f e n (equiv x n α) = equiv y n (act (toSSet.map f) (pt_map f e) n α) := by
  induction α using Quot.ind with | _ p =>
  have h : post f e (loop p) = loop (send (toSSet.map f) (pt_map f e) p) := by
    ext t
    rfl
  exact congrArg (fun q : Ω^ (Fin (n+1)) U y => (⟦q⟧ : π_ (n+1) U y)) h

def evaluation (x : T) : Real x ⟶ T :=
  (sSetTopAdj.homEquiv _ _).symm (basedSubcomplex (pt x)).ι

lemma eval_unit (x : T) :
    sSetTopAdj.unit.app (K x) ≫ toSSet.map (evaluation x) = (basedSubcomplex (pt x)).ι := by
  erw [← sSetTopAdj.homEquiv_unit,evaluation,Equiv.apply_symm_apply]

lemma eval_vertex (x : T) : evaluation x (vertex x) = x := by
  apply (TopCat.toSSetObj₀Equiv (X := T)).symm.injective
  change pt _ = pt _
  rw [← pt_map (evaluation x) rfl,← vEq]
  exact congrArg (fun m : K x ⟶ toSSet.obj T => m.app _ (a x)) (eval_unit x)

theorem evaluation_class (α : C x n) :
    induced (evaluation x) (eval_vertex x) n (source x n α) = target x n α := by
  change induced _ _ _ (equiv _ _ (realClasses x n α)) =
    equiv _ _ (homotopyClassesEquiv (pt x) n α)
  rw [natural]
  apply congrArg (equiv x n)
  induction α using Quot.ind with | _ p =>
  apply congrArg (HomotopyClasses.mk (Z := toSSet.obj T) (x := pt x) (n := n+1))
  apply RelativeMorphism.ext
  change (p.map ≫ sSetTopAdj.unit.app (K x)) ≫ toSSet.map (evaluation x) =
    p.map ≫ (basedSubcomplex (pt x)).ι
  erw [Category.assoc,eval_unit]
end
end NaturalCoherence.Stick
