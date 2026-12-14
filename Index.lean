module

public import LiftIso

@[expose] public section

open CategoryTheory SSet Simplicial Opposite Limits
namespace NaturalCoherence.Indexed
noncomputable section
universe u
structure Shape (X : SSet.{u}) where
  n : SimplexCategory
  x : X.obj (op n)
variable {X : SSet.{u}}
structure Arr (a b : Shape X) where
  f : a.n ⟶ b.n
  w : X.map f.op b.x = a.x
@[ext] lemma Arr.ext {a b : Shape X} {f g : Arr a b} (h : f.f = g.f) : f = g := by
  cases f; cases g; congr
instance : Category (Shape X) where
  Hom := Arr
  id a := ⟨𝟙 _,by simp⟩
  comp f g := ⟨f.f ≫ g.f,by rw [op_comp,Functor.map_comp,types_comp_apply,g.w,f.w]⟩
  id_comp _ := Arr.ext (Category.id_comp _)
  comp_id _ := Arr.ext (Category.comp_id _)
  assoc _ _ _ := Arr.ext (Category.assoc _ _ _)

def Last {a b : Shape X} (f : a ⟶ b) :=
  (Arr.f f).toOrderHom (Fin.last a.n.len) = Fin.last b.n.len

structure Contract (X : SSet.{u}) where
  t : Shape X
  endpt : IsTerminal t
  last : ∀ i, Last (endpt.from i)
def singleton (h : IsTerminal X) : Contract X := by
  have uniq (n : SimplexCategory) (a b : X.obj (op n)) : a = b := by
    exact yonedaEquiv.symm.injective (h.hom_ext _ _)
  let t : Shape X := ⟨⦋0⦌,yonedaEquiv (h.from Δ[0])⟩
  let toT (a : Shape X) : a ⟶ t := ⟨SimplexCategory.const a.n ⦋0⦌ 0,uniq _ _ _⟩
  have ht : IsTerminal t := IsTerminal.ofUniqueHom toT (fun a f =>
    Arr.ext (by change (Arr.f f : a.n ⟶ ⦋0⦌) = _; exact Subsingleton.elim _ _))
  exact ⟨t,ht,fun i => Subsingleton.elim (α := Fin 1) _ _⟩
end
end NaturalCoherence.Indexed

