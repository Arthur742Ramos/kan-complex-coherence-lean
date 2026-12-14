module

public import NaturalCoherence.Covariant
public import NaturalCoherence.HomotopyDiagonal
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal
noncomputable section
universe u
variable {X Y : SSet.{u}} {G : Type u} [Groupoid.{u} G]

def interval : (Δ[1] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
  ⟨yonedaEquiv (𝟙 Δ[1]),by apply (stdSimplex.obj₀Equiv.{u} (n := 1)).injective; rfl,by apply (stdSimplex.obj₀Equiv.{u} (n := 1)).injective; rfl⟩

def slide (X : SSet.{u}) :
    mapHomotopyCategory (ι₀ (X := X)) ⟶ mapHomotopyCategory ι₁ where
  app x := Truncated.HomotopyCategory.homMk
    (Truncated.Edge.tensor (.id (X := (truncation 2).obj X) (HomotopyCategory.objEquiv x)) interval.toTruncated)
  naturality x y f := by
    induction f using HomotopyCategory.hom_rec with
    | homMk e => exact Truncated.HomotopyCategory.BinaryProduct.square e.toTruncated interval.toTruncated
    | comp f g h k => erw [Functor.map_comp,Functor.map_comp,Category.assoc,k,← Category.assoc,h,Category.assoc]

def decode (f : X ⟶ nerve G) : X.HomotopyCategory ⥤ G :=
  ((nerveAdjunction.homEquiv X (Cat.of G)).symm f).toFunctor
def encode (F : X.HomotopyCategory ⥤ G) : X ⟶ nerve G :=
  (nerveAdjunction.homEquiv X (Cat.of G)) F.toCatHom

lemma decode_encode (F : X.HomotopyCategory ⥤ G) : decode (encode F) = F := by
  unfold decode encode
  rw [Equiv.symm_apply_apply]
  rfl
lemma decode_comp (i : X ⟶ Y) (f : Y ⟶ nerve G) :
    decode (i ≫ f) = mapHomotopyCategory i ⋙ decode f := by
  unfold decode
  erw [Adjunction.homEquiv_naturality_left_symm]
  rfl

def homIso {f g : X ⟶ nerve G} (H : SSet.Homotopy f g) : decode f ≅ decode g := by
  have e (i : X ⟶ X ⊗ Δ[1]) := decode_comp i H.h
  let t := Functor.whiskerRight (slide X) (decode H.h)
  have h : mapHomotopyCategory ι₀ ⋙ decode H.h ≅ mapHomotopyCategory ι₁ ⋙ decode H.h :=
    NatIso.ofComponents (fun x => asIso (t.app x)) (fun f => t.naturality f)
  rw [← e,← e,H.h₀,H.h₁] at h
  exact h

end
end NaturalCoherence.PiTransfer
