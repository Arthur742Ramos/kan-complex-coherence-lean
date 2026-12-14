module

public import Decor
public import NaturalCoherence.GaugeSquare

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
open GeometricTrack GeometricTrackClasses FillerTrees
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

variable (F G : NewFillers K)

theorem binary {c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    classOf (K.realizedPath2 (kappa G F (.node (.leaf p) (.leaf q)))) =
      classOf (K.realizedPath2 (chi G F p q)) := by
  rw [kappa_transport,chi_transport]
  simp only [v]
  erw [horizontal_id (K.realizedEdge p) (K.realizedEdge q),Category.id_comp,Category.id_comp]
  <;> rfl

theorem inverse (T : Expr K a b) :
    classOf (K.realizedPath2 (kappa G F (tree T))) ≫ classOf (K.realizedPath2 (kappa F G (tree T))) =
      𝟙 _ := by
  rw [comparison,comparison,Category.assoc,← Category.assoc (coord F T),
    Groupoid.comp_inv,Category.id_comp,Groupoid.inv_comp]

theorem structural {T U : Expr K a b} (R : Route T U) :
    classOf (K.realizedPath2 (value G (.structural R))) ≫ classOf (K.realizedPath2 (kappa G F (tree U))) =
      classOf (K.realizedPath2 (kappa G F (tree T))) ≫ classOf (K.realizedPath2 (value F (.structural R))) :=
  native_square G F (.structural R)

theorem unit_constraint (a : K.Obj) :
    classOf (K.realizedPath2 (kappa G F (tree (.unit (a := a))))) = 𝟙 _ := by
  change classOf (K.realizedPath2 (K.reflPath2 (K.reflPath a))) = 𝟙 _
  rw [K.realized_identity_transport,classOf_refl]
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
