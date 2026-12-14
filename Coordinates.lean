module

public import PrivateBase

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Pointed
noncomputable section
variable (N : KanComplex) {x : N.Obj} {p q : N.PathSpace x x}

def atReference (y : VerticalClasses.Hom N p q) :
    π_ 2 _ (N.toSimplicialSet.realizedVertex x) ≃ VerticalClasses.Hom N p q :=
  (Pi2Torsor.pi2MulEquiv _).toEquiv.trans (N.trackRefEquiv y)

theorem reference_apply (y : VerticalClasses.Hom N p q)
    (g : π_ 2 _ (N.toSimplicialSet.realizedVertex x)) : atReference N y g = g • y := rfl

theorem nullComparison
    (hp : Nonempty ((N.realizedEdge p).Homotopy (_root_.Path.refl _)))
    (hq : Nonempty ((N.realizedEdge q).Homotopy (_root_.Path.refl _))) :
    Nonempty (VerticalClasses.Hom N p q) :=
  (ACPrivate.inhabited_iff N).mpr ⟨hp.some.trans hq.some.symm⟩

def Coordinates (G : Type) [Group G] (p q : N.PathSpace x x) : Prop :=
  Nonempty (VerticalClasses.Hom N p q) ∧
  ∃ e : π_ 2 _ (N.toSimplicialSet.realizedVertex x) ≃* G,
    ∀ y : VerticalClasses.Hom N p q, ∃ z : G ≃ VerticalClasses.Hom N p q,
      ∀ g, z g = e.symm g • y

theorem coordinates {G : Type} [Group G]
    (e : π_ 2 _ (N.toSimplicialSet.realizedVertex x) ≃* G)
    (hp : Nonempty ((N.realizedEdge p).Homotopy (_root_.Path.refl _)))
    (hq : Nonempty ((N.realizedEdge q).Homotopy (_root_.Path.refl _))) :
    Coordinates N G p q :=
  ⟨nullComparison N hp hq,e,fun y => ⟨e.symm.toEquiv.trans (atReference N y),fun _ => rfl⟩⟩

def trivialGroup {G : Type} [Group G] (h : Subsingleton G) : G ≃* Multiplicative (ZMod 1) where
  toEquiv := { toFun := fun _ => 1, invFun := fun _ => 1
               left_inv := fun _ => h.elim _ _, right_inv := fun _ => Subsingleton.elim _ _ }
  map_mul' _ _ := (one_mul _).symm
end
end NaturalCoherence.Pointed
