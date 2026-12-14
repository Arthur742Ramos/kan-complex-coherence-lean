module

public import Cut
public import LiftIso

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps HomotopyDiagonal
noncomputable section
universe u
abbrev W := nerve Space.{u}
abbrev Z := (free W.{u}).X
abbrev sets : ObjectProperty Space.{u} := IsSetSpace
def shrink : sets.{u}.ι ⟶ sets.ι ⋙ components ⋙ discrete where
  app x := collapse x.property
  naturality _ _ f := Weak.ext (natural f.hom)
variable (a : W.{u} _⦋0⦌) (ha : good (π₀.mk a))
include ha in
lemma good_cut (n : SimplexCategoryᵒᵖ) (x : W.{u}.obj n) (i : Fin (n.unop.len+1)) :
    IsSetSpace ((show ComposableArrows Space.{u} n.unop.len from (cut good a).app n x).obj i) := by
  classical
  let y := (cut good a).app n x
  let θ := (SimplexCategory.const ⦋0⦌ n.unop i).op
  change good (π₀.mk (W.map θ y))
  dsimp only [y]
  rw [← (cut good a).naturality_apply θ x]
  let z := W.map θ x
  change good (π₀.mk (if good ((toDiscπ₀ W).app _ z) then z else (const a : W ⟶ W).app _ z))
  rw [toDiscπ₀_app_zero]
  split
  · assumption
  · exact ha

lemma lift_congr {n : ℕ} (s t : ComposableArrows Space.{u} n)
    (hs : ∀ i, sets (s.obj i)) (ht : ∀ i, sets (t.obj i)) (e : s = t) :
    sets.lift s hs = sets.lift t ht := by subst t; rfl

def liftInside (r : W.{u} ⟶ W.{u})
    (hr : ∀ n (x : W.obj n) (i : Fin (n.unop.len+1)),
      sets ((show ComposableArrows Space.{u} n.unop.len from r.app n x).obj i)) :
    W.{u} ⟶ nerve sets.{u}.FullSubcategory where
  app n := ↾fun x => sets.lift (show ComposableArrows Space.{u} n.unop.len from
    r.app n x) (hr n x)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext; intro x
    exact lift_congr (n := m.unop.len)
      (r.app m (W.map f x)) (W.map f (r.app n x)) (hr m (W.map f x))
      (fun i => hr n x ((SimplexCategory.toCat.map f.unop).toFunctor.obj i))
      (r.naturality_apply f x)

def inside (h : good (π₀.mk a)) := liftInside (cut good a) (good_cut a h)
end
end NaturalCoherence.PiTransfer

