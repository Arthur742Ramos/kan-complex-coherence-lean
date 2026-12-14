module

public import CoreRead

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.CorePi
open QuasiCore SSet.FundamentalGroupoid
noncomputable section
universe u
variable {Q : SSet.{u}} [Q.Quasicategory]
instance faithful : (read Q).Faithful where
  map_injective := by
    intro a b f g h
    obtain ⟨x,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective a
    obtain ⟨y,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective b
    obtain ⟨f,rfl⟩ := represent f
    obtain ⟨g,rfl⟩ := represent g
    erw [read_map,read_map] at h
    have e : value f = value g := congrArg (fun i => i.iso.hom) h
    have a := rel (f := f) (g := Edge.id y) (h := g) (by erw [one,Category.comp_id,e])
    erw [homMk_id,Category.comp_id] at a
    exact a
instance full : (read Q).Full where
  map_surjective := by
    intro a b f
    obtain ⟨x,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective a
    obtain ⟨y,rfl⟩ := SSet.FundamentalGroupoid.mk_surjective b
    change obj x ⟶ obj y at f
    let i : hoObj x.val ≅ hoObj y.val := f.iso
    obtain ⟨e,he⟩ := present (x := x) (y := y) i.hom
    refine ⟨homMk e,?_⟩
    erw [read_map]
    exact Core.hom_ext he

def endAut {C : Type*} [Category* C] (X : C) :
    CategoryTheory.End (⟨X⟩ : Core C) ≃* CategoryTheory.Aut X where
  toFun f := CategoryTheory.Aut.of f.asHom.iso
  invFun g := CategoryTheory.End.of ⟨g.asIso⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def loopAut (x : (V Q) _⦋0⦌) :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk x) ≃* CategoryTheory.Aut (hoObj x.val) :=
  ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (read Q)).mulEquivEnd
    (SSet.FundamentalGroupoid.mk x)).trans (endAut (hoObj x.val))
end
end NaturalCoherence.CorePi

