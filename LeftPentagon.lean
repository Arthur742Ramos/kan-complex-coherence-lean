module

public import Gauge

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open GeometricTrack GeometricTrackClasses
noncomputable section
variable {K : KanComplex} {a b c d e : K.Obj}

def short (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) (P : Expr K d e) :
    Route (.node (.node (.node L M) N) P) (.node L (.node M (.node N P))) :=
  .trans (.assoc (.node L M) N P) (.assoc L M (.node N P))
def longLeft (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) (P : Expr K d e) :
    Route (.node (.node (.node L M) N) P) (.node L (.node M (.node N P))) :=
  .trans (.trans (.left (.assoc L M N) P) (.assoc L (.node M N) P)) (.right L (.assoc M N P))

theorem left_track (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) (P : Expr K d e) :
    classOf (K.realizedPath2 (selected (short L M N P))) =
      classOf (K.realizedPath2 (selected (longLeft L M N P))) := by
  rw [unital_equal_duration_normal_form,unital_equal_duration_normal_form]

theorem exactPentagon (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3
      (K.transPath2 (K.associatorPath2 (K.compPath p q) r s) (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2 (K.transPath2 (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
        (K.associatorPath2 p (K.compPath q r) s)) (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) :=
  (ConstructorEquations.path3_iff_class K _ _).mpr (left_track (K := K) (.leaf p) (.leaf q) (.leaf r) (.leaf s))
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
