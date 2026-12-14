module

public import Defects
public import NaturalCoherence.AppendixAWordPentagon
public import LeftPentagon

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda.ExtensionalKan EqualDuration.Unital GeometricTrackClasses
namespace NaturalCoherence.AppendixA.Labelled
noncomputable section
variable {K : KanComplex} {a b c d e : K.Obj}
    (x : Expr K a b) (y : Expr K b c) (z : Expr K c d) (s : Expr K d e)

theorem backs :
    tri K (K.pentagonInnerBackTriangle (edge x) (edge y) (edge z) (edge s)) =
    tri K (K.pentagonRightBackTriangle (edge x) (edge y) (edge z) (edge s)) := by
  let f := Route.symm (short x y z s)
  have l := (normalized_iff f _).mp (innerNormal x y z s f)
  have r := (normalized_iff f _).mp (outerNormal x y z s f)
  apply (cancel_epi (horizontal (u x) (u (.node y (.node z s))))).mp
  exact (cancel_epi (split f).hom).mp (l.trans r.symm)

theorem front (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (t : K.PathSpace d e) :
    classOf (K.realizedPath2 (K.pentagonInnerRightFrontPath2 p q r t)) = 𝟙 _ := by
  apply horizontal_left_injective_word (K.realizedEdge p)
  rw [horizontal_id]
  have h := realized_innerBack_eq_whisker_front K p q r t
  have eq : tri K (K.pentagonInnerBackTriangle p q r t) = tri K (K.pentagonRightBackTriangle p q r t) :=
    backs (.leaf p) (.leaf q) (.leaf r) (.leaf t)
  rw [eq] at h
  exact (cancel_mono _).mp (h.symm.trans (Category.id_comp _).symm)
theorem contract (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (t : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r t)
      (K.reflPath2 (K.compPath q (K.compPath r t)))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  rw [front,K.realized_identity_transport,classOf_refl]
end
end NaturalCoherence.AppendixA.Labelled
