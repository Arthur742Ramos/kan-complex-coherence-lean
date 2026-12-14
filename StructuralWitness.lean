module

public import NaturalCoherence.UnitalStructural

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.StructuralWitness
open EqualDuration.Unital
noncomputable section

variable {K L : NKan} {a b : K.Obj} {T U : Expr K a b}
abbrev Shell (D E : Decorated T U) := K.Path3 (selectedDecorated D) (selectedDecorated E)
def push (f : NKan.Hom K L) {D E : Decorated T U} (w : Shell D E) :
    Shell (f.mapDecorated D) (f.mapDecorated E) where
  simplex := f.map 3 w.simplex
  face0 := by
    rw [← f.map_face 2 0 _ (by decide),w.face0]
    change f.map 2 (K.degen 1 1 (K.degen 0 0 b)) = L.degen 1 1 (L.degen 0 0 (f.map 0 b))
    rw [f.map_degen 1 1 _ (by decide),f.map_degen 0 0 _ (by decide)]
  face1 := by rw [← f.map_face 2 1 _ (by decide),w.face1,f.selectedDecorated_map]
  face2 := by rw [← f.map_face 2 2 _ (by decide),w.face2,f.selectedDecorated_map]
  face3 := by
    rw [← f.map_face 2 3 _ (by decide),w.face3]
    exact (f.reflPath2_map _ _ (f.edge_map T)).symm

def parallel (R S : Route T U) : Shell (.structural R) (.structural S) :=
  Classical.choice ((decorated_classification _ _).mpr (uCast_unique R S))

def square {T' U' : Expr K a b} {P : Action T T'} {Q : Action U U'} (R : MatchedRoute P Q) :
    Shell (.trans (.leaves P) (.structural (targetRoute R)))
      (.trans (.structural (sourceRoute R)) (.leaves Q)) :=
  Classical.choice (unital_leaf_path3_naturality R)

section
variable {A : SSet.{0}} {p q : (free A).toNKan.Obj}
    {V W : Expr (free A).toNKan p q}
abbrev ev (Y : ChosenKan.{0}) (x : A ⟶ Y.X) := ChosenKan.Hom.toN (lift Y x)
def atInput {D E : Decorated V W} (w : Shell D E) (Y : ChosenKan.{0}) (x : A ⟶ Y.X) :
    Shell ((ev Y x).mapDecorated D) ((ev Y x).mapDecorated E) := push (ev Y x) w

theorem natural {D E : Decorated V W} (w : Shell D E) {Y Z : ChosenKan.{0}} (g : Y ⟶ Z) (x : A ⟶ Y.X) :
    g.hom.app _ (atInput w Y x).simplex = (atInput w Z (x ≫ g.hom)).simplex := by
  change (lift Y x ≫ g).hom.app _ w.simplex = (lift Z (x ≫ g.hom)).hom.app _ w.simplex
  rw [lift_comp_strict]
end
end
end NaturalCoherence.StructuralWitness
