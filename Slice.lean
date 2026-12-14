module

public import PairTransfer
public import NaturalCoherence.PresheafEvaluation

@[expose] public section

open CategoryTheory Limits SSet Simplicial
namespace NaturalCoherence.PiTransfer
open SpaceWeakMaps SpaceWeakMaps.Covariant
noncomputable section
universe u
variable {B : SSet.{u}} (t : IsTerminal B)
lemma obj_eq (P : Obj B) : (overPoint t).obj ((forget t).obj P) = P := by
  obtain ⟨⟨X,⟨⟩,f⟩⟩ := P
  change (⟨Over.mk (t.from X)⟩ : Obj B) = ⟨Over.mk f⟩
  rw [t.hom_ext (t.from X) f]

lemma slice_eq : forget t ⋙ overPoint t = 𝟭 (Obj B) := by
  refine CategoryTheory.Functor.ext (obj_eq t) ?_
  intro P Q f
  have aux (A D : Obj B) (e : A = D) :
      (eqToHom e : A ⟶ D).val.left = eqToHom (congrArg (fun x : Obj B => x.p.left) e) := by
    subst e; rfl
  apply Subtype.ext
  apply Over.OverMorphism.ext
  simp only [Functor.comp_map,Functor.id_map]
  change f.val.left = (eqToHom (obj_eq t P)).val.left ≫ f.val.left ≫ (eqToHom (obj_eq t Q).symm).val.left
  rw [aux,aux]
  change f.val.left = 𝟙 P.p.left ≫ f.val.left ≫ 𝟙 Q.p.left
  simp

def sliceIso : nerve (Obj B) ≅ nerve Space.{u} where
  hom := nerveMap (forget t)
  inv := nerveMap (overPoint t)
  hom_inv_id := by
    change nerveMap (forget t ⋙ overPoint t) = nerveMap (𝟭 _)
    rw [slice_eq]
  inv_hom_id := rfl

def pointIso : profunctorHom star.{u} star.{u} ≅ (free (nerve Space.{u})).X :=
  (freeFunctor ⋙ ChosenKan.forget).mapIso (sliceIso terminalBase)
end
end NaturalCoherence.PiTransfer

