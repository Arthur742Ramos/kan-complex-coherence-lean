module

public import NaturalCoherence.AppendixADefect
public import NaturalCoherence.AppendixATracks
public import AutomaticCoherence.EqualDurationUnitalNativeTransport

@[expose] public section


open CategoryTheory Bicategory
namespace NaturalCoherence.AppendixA.Labelled
open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrack GeometricTrackClasses EqualDuration.Unital
noncomputable section
variable {K : KanComplex} {a b c d : K.Obj}
  {x : Expr K a b} {y : Expr K b c} {z : Expr K c d}
  {p : Expr K a c} {q : Expr K b d} {r : Expr K a d}

theorem routes {l m : Expr K a b} (f g : Route l m) :
    classOf (ambient f) = classOf (ambient g) := by
  apply (cancel_epi (classOf (referenceTrack l))).mp
  rw [ambient_reference_class, ambient_reference_class]

abbrev ref (x : Expr K a b) := classOf (referenceTrack x)

/-- The inverse split runs both reference tracks, reassociates, then
returns to the equal-time traversal of the target. -/
def join (f : Route (.node x y) p) :
    PObj ((uniform x).trans (uniform y)) ⟶ PObj (uniform p) :=
  horizontal (ref x) (ref y) ≫ classOf (ambient f) ≫ Groupoid.inv (ref p)

theorem join_independent (f g : Route (.node x y) p) : join f = join g := by
  unfold join
  erw [routes f g]
  rfl

theorem join_node (x : Expr K a b) (y : Expr K b c) :
    join (.id (.node x y)) =
      horizontal (ref x) (ref y) ≫ Groupoid.inv (ref (.node x y)) := by
  unfold join
  erw [ambient, classOf_refl, Category.id_comp]
  rfl

theorem join_ambient (f : Route (.node x y) p) :
    join f ≫ ref p = horizontal (ref x) (ref y) ≫ classOf (ambient f) := by
  simp only [join, Category.assoc, Groupoid.inv_comp, Category.comp_id]

theorem schedule (f : Route (.node x y) p) (g : Route (.node y z) q)
    (h : Route (.node p z) r) (k : Route (.node x q) r) :
    horizontal (join f) (𝟙 _) ≫ join h =
      classOf (Path.Homotopy.transAssoc (uniform x) (uniform y) (uniform z)) ≫
        horizontal (𝟙 _) (join g) ≫ join k := by
  have e := routes (.trans (.left f z) h)
    (.trans (.assoc x y z) (.trans (.right x g) k))
  dsimp only [ambient, path] at e
  erw [classOf_trans, classOf_trans, classOf_trans, classOf_hcomp, classOf_hcomp, classOf_refl, classOf_refl] at e
  have nat := ambient_associator_natural (referenceTrack x) (referenceTrack y) (referenceTrack z)
  apply (cancel_mono (ref r)).mp
  simp only [Category.assoc, join_ambient]
  rw [← Category.assoc, ← horizontal_comp, join_ambient, Category.id_comp]
  rw [← Category.assoc (horizontal (𝟙 _) (join g)), ← horizontal_comp, join_ambient, Category.id_comp]
  have l := horizontal_comp (horizontal (ref x) (ref y)) (classOf (ambient f)) (ref z) (𝟙 _)
  have m := horizontal_comp (ref x) (𝟙 _) (horizontal (ref y) (ref z)) (classOf (ambient g))
  rw [Category.comp_id] at l m
  unfold ref at *
  erw [l,m,Category.assoc,e,← Category.assoc, nat]
  simp only [Category.assoc]

def split (f : Route (.node x y) p) := (geomIso (join f)).symm

theorem normalize (f : Route (.node x y) p) (τ : K.Triangle (edge x) (edge p) (edge y))
    (he : horizontal (coordinates x) (coordinates y) ≫ tri K τ =
      classOf (ambient f) ≫ coordinates p) :
    (split f).hom ≫ horizontal (u x) (u y) ≫ tri K τ = u p := by
  apply (cancel_epi (join f)).mp
  rw [← Category.assoc, show join f ≫ (split f).hom = 𝟙 _ from Groupoid.comp_inv _, Category.id_comp]
  change horizontal (ref x ≫ coordinates x) (ref y ≫ coordinates y) ≫ tri K τ =
    join f ≫ ref p ≫ coordinates p
  rw [horizontal_comp, Category.assoc, he, ← Category.assoc (join f), join_ambient]
  exact (Category.assoc _ _ _).symm

theorem composition (x : Expr K a b) (y : Expr K b c) :
    (split (.id (.node x y))).hom ≫ horizontal (u x) (u y) ≫
      tri K (K.compTriangle (edge x) (edge y)) = u (.node x y) := by
  apply normalize
  erw [ambient, classOf_refl, Category.id_comp]
  rfl

theorem sourceUnit (x : Expr K a b) :
    (split (.unitL x)).hom ≫ horizontal (u (.unit (a := a))) (u x) ≫
      tri K (K.sourceDegenerateTriangle (edge x)) = u x := by
  apply normalize
  unfold tri
  erw [K.realized_source_degenerate_transport]
  exact left_unit_shift (K.realizedRefl a) (coordinates x)

theorem structural {w : Expr K a b} (l : Route x w) :
    (split (.trans (.unitR x) l)).hom ≫ horizontal (u x) (u (.unit (a := b))) ≫
      tri K (selected l).toTriangle = u w := by
  apply normalize
  unfold tri
  erw [K.realized_pinched_transport, ← Category.assoc, right_unit_shift (K.realizedRefl b) (coordinates x),
    Category.assoc, native_transport l, ambient, classOf_trans, Category.assoc]
  rfl

section Generic
universe u₀ v₀ w₀
variable {B : Type u₀} [Bicategory.{w₀,v₀} B]
theorem right_faithful {a b c : B} (f : b ⟶ c) (g : c ⟶ b)
    (e₀ : f ≫ g ≅ 𝟙 b) {h k : a ⟶ b} {η θ : h ⟶ k} (e : η ▷ f = θ ▷ f) : η = θ := by
  have e1 : η ▷ (f ≫ g) = θ ▷ (f ≫ g) := by
    rw [whiskerRight_comp, whiskerRight_comp, e]
  have e2 : η ▷ 𝟙 b = θ ▷ 𝟙 b := by
    apply (cancel_epi (h ◁ e₀.hom)).1
    rw [whisker_exchange, whisker_exchange, e1]
  simpa using e2
end Generic

local instance geo {X : Type*} [TopologicalSpace X] : Bicategory (GeometricPathVertex X) :=
  pathBicategory X

abbrev V (K : KanComplex) (a : K.Obj) : GeometricPathVertex K.toSimplicialSet.realization :=
  ⟨K.toSimplicialSet.realizedVertex a⟩
abbrev W (x : Expr K a b) : V K a ⟶ V K b := PObj (uniform x)
abbrev J (x : Expr K a b) : V K a ⟶ V K b := PObj (K.realizedEdge (edge x))

def ξ (f : Route (.node x y) p) (τ : K.Triangle (edge x) (edge p) (edge y)) :
    W p ⟶ W p :=
  faceDefect (x := W x) (y := W y) (p := W p) (X := J x) (Y := J y) (P := J p)
    (split f) (geomIso (u x)) (geomIso (u y)) (geomIso (u p)) (tri K τ)

theorem normalized_iff (f : Route (.node x y) p) (τ : K.Triangle (edge x) (edge p) (edge y)) :
    ξ f τ = 𝟙 _ ↔
      (split f).hom ≫ horizontal (u x) (u y) ≫ tri K τ = u p := by
  change (split f).hom ≫ horizontal (u x) (𝟙 (PObj (uniform y))) ≫
    horizontal (𝟙 (PObj (K.realizedEdge (edge x)))) (u y) ≫ tri K τ ≫
    Groupoid.inv (u p) = 𝟙 (PObj (uniform p)) ↔ _
  rw [← Category.assoc (horizontal (u x) _), ← horizontal_comp, Category.comp_id, Category.id_comp]
  exact (cancel_mono (u p)).symm.trans (by
    simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id, Category.id_comp])

variable (f : Route (.node x y) p) (g : Route (.node y z) q)
    (h : Route (.node p z) r) (k : Route (.node x q) r)
    {A : K.Triangle (edge x) (edge p) (edge y)}
    {D : K.Triangle (edge y) (edge q) (edge z)}
    {C : K.Triangle (edge p) (edge r) (edge z)}
    {E : K.Triangle (edge x) (edge r) (edge q)}

theorem equation (T : K.Tetrahedron D C E A) :
    hatLeft (p := W p) (z := W z) (r := W r) (split h) (ξ f A) ≫ ξ h C =
    hatRight (x := W x) (q := W q) (r := W r) (split k) (ξ g D) ≫ ξ k E :=
  faceDefect_equation (x := W x) (y := W y) (z := W z) (p := W p) (q := W q) (r := W r)
    (X := J x) (Y := J y) (Z := J z) (P := J p) (Q := J q) (R := J r)
    (geomIso (u x)) (geomIso (u y)) (geomIso (u z)) (geomIso (u p)) (geomIso (u q)) (geomIso (u r))
    (split f) (split g) (split h) (split k) (tri K A) (tri K D) (tri K C) (tri K E)
    (schedule f g h k) (tetClasses T)

theorem propagate (T : K.Tetrahedron D C E A) :
    (ξ g D = 𝟙 _ → ξ h C = 𝟙 _ → ξ k E = 𝟙 _ → ξ f A = 𝟙 _) ∧
    (ξ f A = 𝟙 _ → ξ h C = 𝟙 _ → ξ k E = 𝟙 _ → ξ g D = 𝟙 _) ∧
    (ξ f A = 𝟙 _ → ξ g D = 𝟙 _ → ξ k E = 𝟙 _ → ξ h C = 𝟙 _) ∧
    (ξ f A = 𝟙 _ → ξ g D = 𝟙 _ → ξ h C = 𝟙 _ → ξ k E = 𝟙 _) := by
  refine defect_propagation (x := W x) (z := W z) (p := W p) (q := W q) (r := W r)
    (split h) (split k) ?_ ?_ _ _ _ _ (equation f g h k T)
  · intro l m e
    exact right_faithful (W z) (PObj (uniform z).symm)
      (geomIso (classOf (Path.Homotopy.reflTransSymm (uniform z)).symm)) e
  · intro l m e
    exact horizontal_left_injective (uniform x) e

end
end NaturalCoherence.AppendixA.Labelled
