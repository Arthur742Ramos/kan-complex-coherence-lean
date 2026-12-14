module

public import Nested

@[expose] public section

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open NaturalCoherence NaturalCoherence.Lambda NaturalCoherence.LambdaKan
namespace ACPrivate
noncomputable section

open HigherTerms ReductionLoops Term LambdaKan.KA2c
namespace OpenDiamond
variable {A : Type} [AddCommGroup A] (c : A)
abbrev first := iter (KA2c A c) default (Nested.first (var 0)).length
abbrev second := iter (KA2c A c) default (Nested.second (var 0)).length
abbrev Cells := (KA2c A c).Path2 (first c) (second c)
theorem same : first c = second c := path_eq _ _
def classes : Quot (fun w z : Cells c => Nonempty ((KA2c A c).Path3 w z)) ≃ A where
  toFun := Quot.lift (fun w => val w.simplex) (fun w z => (nonempty_path3_iff w z).mp)
  invFun n := Quot.mk _ (mkPath2 (first c) (second c) n)
  left_inv w := by
    induction w using Quot.inductionOn with | _ w =>
    exact Quot.sound ((nonempty_path3_iff _ _).mpr (val_mkPath2 _ _ _))
  right_inv n := val_mkPath2 _ _ _
theorem add (w z : Cells c) :
    classes c (Quot.mk _ ((KA2c A c).transPath2 w z)) =
      classes c (Quot.mk _ w) + classes c (Quot.mk _ z) :=
  val_transPath2 w z
end OpenDiamond
end
end ACPrivate
