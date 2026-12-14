module

public import Read

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
lemma same {C : Type u} [Category.{u} C] {T : Type u} (f : nerve C ⟶ disc T)
    (a : C) (h : ∀ c, Nonempty (c ⟶ a)) (m : SimplexCategoryᵒᵖ)
    (x y : (nerve C).obj m) : f.app m x = f.app m y := by
  have conn (c : C) : f.app (op ⦋0⦌) (nerveEquiv.symm c) =
      f.app (op ⦋0⦌) (nerveEquiv.symm a) := by
    obtain ⟨g⟩ := h c
    exact disc_eq_of_π₀_eq (π₀.sound ((nerve.edgeMk g).map f))
  have vert (v : (nerve C).obj m) :
      (show T from f.app m v) = (show T from f.app (op ⦋0⦌) (nerveEquiv.symm a)) := by
    let θ := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    exact (f.naturality_apply θ v).symm.trans (by
      obtain ⟨c,hc⟩ := nerveEquiv.symm.surjective ((nerve C).map θ v)
      exact (congrArg (f.app (op ⦋0⦌)) hc.symm).trans (conn c))
  exact (vert x).trans (vert y).symm

lemma pairSame {i j : Thick.{u} n} (p : i ⟶ j) {X Y : K.{u}} {T : Type u}
    (hx : X = D T) (hy : Y = D T) (f : (i ⟶[SSet.{u}] j) ⟶ X ⟶[SSet.{u}] Y)
    (m : SimplexCategoryᵒᵖ) (x y : (nerve (i ⟶ j)).obj m) : f.app m x = f.app m y := by
  subst X Y
  let a : i ⟶ j := {I := Set.Icc i.as j.as, left := ⟨le_rfl,(SimplicialThickening.Path.le p)⟩,right := ⟨(SimplicialThickening.Path.le p),le_rfl⟩, left_le := fun _ h => h.1, le_right := fun _ h => h.2}
  have h (c : i ⟶ j) : Nonempty (c ⟶ a) := ⟨⟨⟨⟨fun {k} hk => ⟨c.left_le k hk,c.le_right k hk⟩⟩⟩⟩⟩
  let e := discreteMappingIso T T
  apply ((e.app m).toEquiv.symm).injective
  exact same (f ≫ e.inv) a h m x y


theorem right (F : Simplex.{u} n) {T : Type u} (h : ∀ i, F.obj i = D T) :
    straight (read F) = F := by
  refine EnrichedFunctor.ext _ (fun i => rfl) ?_
  intro i j
  erw [eqToHom_refl,Category.comp_id]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  let p : i ⟶ j := (show ComposableArrows (i ⟶ j) m.unop.len from z).obj 0
  have le : i.as ≤ j.as := SimplicialThickening.Path.le p
  let a : i.as.down ⟶ j.as.down := homOfLE (show i.as.down ≤ j.as.down from le)
  change (eHomEquiv SSet ((read F).map a)).app m PUnit.unit = _
  erw [read_map]
  exact pairSame p (h i) (h j) (F.map i j) m _ z

lemma inject (m : SimplexCategoryᵒᵖ) : Function.Injective (embed.{u}.app m) :=
  Function.LeftInverse.injective (g := read (n := m.unop.len)) left

lemma obj {T : Type u} (F : Simplex.{u} n) (i : Fin (n+1))
    (e : Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op F =
      embed.app (op ⦋0⦌) (nerveEquiv.symm (D T))) : F.obj (I i) = D T :=
  congrArg (fun a : Simplex.{u} 0 => a.obj (I 0)) e

end
end NaturalCoherence.Actual

