module

public import Aligned

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
open GeometricTrack GeometricTrackClasses FillerTrees
noncomputable section
variable {K : KanComplex} {a b : K.Obj}

variable (F : NewFillers K) {T U : Expr K a b}

def geometric {T U : Expr K a b} : Decorated T U → (PObj (path T) ⟶ PObj (path U))
  | .structural R => classOf (ambient R)
  | .leaves A => classOf (geomAction A)
  | .trans D E => geometric D ≫ geometric E

lemma geomTransport (D : Decorated T U) :
    coordinates T ≫ classOf (K.realizedPath2 (selectedDecorated D)) =
      geometric D ≫ coordinates U := by
  induction D with
  | structural R => exact native_transport R
  | leaves A => exact chosen_leaf_transport A
  | trans D E h k =>
    simp only [geometric,selectedDecorated,ConstructorEquations.vertical,← Category.assoc,h]
    rw [Category.assoc,k,Category.assoc]

lemma tagGeom (D : Decorated T U) : HEq (geometric (decorate F D)) (geometric D) := by
  induction D with
  | structural R =>
    simp only [decorate,geometric]
    congr 1 <;> first | apply tagPath | apply tagAmbient
  | leaves A =>
    simp only [decorate,geometric]
    congr 1 <;> first | apply tagPath | apply tagAction
  | trans D E h k =>
    simp only [decorate,geometric]
    congr 1 <;> first | assumption | (congr 1; apply tagPath)

def changeEnds {p q p' q' : K.PathSpace a b} (h : p = p') (k : q = q')
    (η : K.Path2 p q) : K.Path2 p' q' := h ▸ k ▸ η
lemma changeTrack {p q p' q' : K.PathSpace a b} (h : p = p') (k : q = q')
    (η : K.Path2 p q) : HEq (classOf (K.realizedPath2 (changeEnds h k η)))
      (classOf (K.realizedPath2 η)) := by subst p' q'; rfl

def value (D : Decorated T U) : K.Path2 (FillerTrees.eval F (tree T)) (FillerTrees.eval F (tree U)) :=
  changeEnds (tagEdge F T) (tagEdge F U)
    (F.path2Back (selectedDecorated (decorate F D)))

lemma conjugate {C : Type*} [Groupoid C] {p p' q q' t t' u u' : C}
    (hp : p = p') (hq : q = q') (ht : t = t') (hu : u = u')
    {f : p ⟶ t} {g : p ⟶ q} {k : q ⟶ u}
    {f' : p' ⟶ t'} {g' : p' ⟶ q'} {k' : q' ⟶ u'}
    (ef : HEq f f') (eg : HEq g g') (ek : HEq k k') :
    HEq (Groupoid.inv f ≫ g ≫ k) (Groupoid.inv f' ≫ g' ≫ k') := by
  subst p' q' t' u'
  rw [eq_of_heq ef,eq_of_heq eg,eq_of_heq ek]

lemma native (D : Decorated T U) :
    classOf (K.realizedPath2 (value F D)) = Groupoid.inv (d F T) ≫ geometric D ≫ d F U := by
  apply eq_of_heq
  refine HEq.trans (changeTrack (tagEdge F T) (tagEdge F U)
    (F.path2Back (selectedDecorated (decorate F D)))) ?_
  change HEq (classOf (F.model.realizedPath2 (selectedDecorated (decorate F D)))) _
  have e := geomTransport (decorate F D)
  have m := congrArg (Groupoid.inv (coordinates (tag F T)) ≫ ·) e
  rw [← Category.assoc,Groupoid.inv_comp,Category.id_comp] at m
  rw [m]
  exact conjugate (congrArg PObj (tagPath F T)) (congrArg PObj (tagPath F U))
    (congrArg (fun p => PObj (K.realizedEdge p)) (tagEdge F T))
    (congrArg (fun p => PObj (K.realizedEdge p)) (tagEdge F U))
    (tagCoord F T) (tagGeom F D) (tagCoord F U)

theorem native_square (G : NewFillers K) (D : Decorated T U) :
    classOf (K.realizedPath2 (value F D)) ≫ classOf (K.realizedPath2 (kappa F G (tree U))) =
      classOf (K.realizedPath2 (kappa F G (tree T))) ≫ classOf (K.realizedPath2 (value G D)) := by
  rw [native,native,directed,directed,Category.assoc,Category.assoc,← Category.assoc (d F U),
    Groupoid.comp_inv,Category.id_comp,Category.assoc,← Category.assoc (d G T),
    Groupoid.comp_inv,Category.id_comp]
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Gauge
