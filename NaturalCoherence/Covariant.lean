module

public import NaturalCoherence.ClassificationLoops
public import NaturalCoherence.KleisliAtPoint
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

@[expose] public section


/-! Covariant slice presentation of the space-valued profunctor hom.
We take all simplicial sets over X × Yᵒᵖ, with weak equivalences
detected on relative mapping complexes into left fibrations with Kan
fibres. At a terminal base the comparison is proved, not postulated.
Global composition and the straightening theorem are separate issues. -/
open CategoryTheory Limits SSet Simplicial MonoidalClosed CartesianMonoidalCategory
namespace NaturalCoherence.SpaceWeakMaps.Covariant
noncomputable section
universe u
variable {B : SSet.{u}} {X Y Z : Over B}

def LeftTest (Z : Over B) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+2)) (h : (Λ[n+1,i] : SSet.{u}) ⟶ Z.left)
    (b : (Δ[n+1] : SSet.{u}) ⟶ B),
    (i ≠ Fin.last _ ∨ ∃ a : ⊤_ SSet.{u} ⟶ B, b = terminal.from _ ≫ a) →
    h ≫ Z.hom = Λ[n+1,i].ι ≫ b →
    ∃ s : (Δ[n+1] : SSet.{u}) ⟶ Z.left, Λ[n+1,i].ι ≫ s = h ∧ s ≫ Z.hom = b

lemma left_terminal (t : IsTerminal B) (Z : Over B) : LeftTest Z ↔ KanComplex Z.left := by
  constructor
  · intro hz
    let K : ChosenKan.{u} :=
      { X := Z.left
        fill := fun {n i} h => (hz n i h (t.from _) (.inr ⟨t.from _,t.hom_ext _ _⟩)
          (t.hom_ext _ _)).choose
        fill_spec := fun {n i} h => (hz n i h (t.from _) (.inr ⟨t.from _,t.hom_ext _ _⟩)
          (t.hom_ext _ _)).choose_spec.1 }
    exact ChosenKan.kanComplex K
  · intro hz n i h b _ _
    exact ⟨_,(ChosenKan.ofKanComplex Z.left).fill_spec h,t.hom_ext _ _⟩

def pt (X : Over B) : ⊤_ SSet.{u} ⟶ (ihom X.left).obj B := curry (fst _ _ ≫ X.hom)

abbrev maps (X Z : Over B) := pullback ((ihom X.left).map Z.hom) (pt X)

def preMap (f : X ⟶ Y) (Z : Over B) : maps Y Z ⟶ maps X Z :=
  pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre f.left).app Z.left)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, pullback.condition,
        Category.assoc]
      congr 1
      apply uncurry_injective
      unfold pt
      rw [uncurry_pre_app, uncurry_curry, uncurry_curry, ← Category.assoc,
        whiskerRight_fst, Category.assoc, Over.w])

lemma pre_fst (f : X ⟶ Y) (Z : Over B) : preMap f Z ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (MonoidalClosed.pre f.left).app Z.left := pullback.lift_fst _ _ _

lemma pre_id (X Z : Over B) : preMap (𝟙 X) Z = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [pre_fst, Over.id_left, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · exact terminal.hom_ext _ _

lemma pre_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (W : Over B) :
    preMap (f ≫ g) W = preMap g W ≫ preMap f W := by
  apply pullback.hom_ext
  · rw [pre_fst, Over.comp_left, MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc,
      pre_fst, ← Category.assoc (preMap g W), pre_fst, Category.assoc]
  · exact terminal.hom_ext _ _

def EquivOver (f : X ⟶ Y) := ∀ Z : Over B, LeftTest Z → Function.Bijective (mapπ₀ (preMap f Z))

def forgetIso (t : IsTerminal B) (X Z : Over B) :
    maps X Z ≅ (ihom X.left).obj Z.left where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (terminal.from _) (by apply uncurry_injective; exact t.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact terminal.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

lemma iso_bij {A C : SSet.{u}} (e : A ≅ C) : Function.Bijective (mapπ₀ e.hom) :=
  bij_of_inverse _ e.inv e.hom_inv_id e.inv_hom_id

lemma relative_test (t : IsTerminal B) (f : X ⟶ Y) (Z : Over B) :
    Function.Bijective (mapπ₀ (preMap f Z)) ↔
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre f.left).app Z.left)) := by
  have e : mapπ₀ (forgetIso t X Z).hom ∘ mapπ₀ (preMap f Z) =
      mapπ₀ ((MonoidalClosed.pre f.left).app Z.left) ∘ mapπ₀ (forgetIso t Y Z).hom := by
    ext a
    simp only [Function.comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun k => mapπ₀ k a) (pre_fst f Z)
  rw [← Function.Bijective.of_comp_iff' (iso_bij (forgetIso t X Z)) (mapπ₀ (preMap f Z)), e,
    Function.Bijective.of_comp_iff _ (iso_bij (forgetIso t Y Z))]

lemma equiv_terminal (t : IsTerminal B) (f : X ⟶ Y) : EquivOver f ↔ Test f.left := by
  constructor
  · intro h W hw
    let A := Over.mk (t.from W)
    exact (relative_test t f A).mp (h A ((left_terminal t A).mpr hw))
  · intro h W hw
    exact (relative_test t f W).mpr (@h W.left ((left_terminal t W).mp hw))

structure Obj (B : SSet.{u}) where
  p : Over B

instance : Category (Obj B) where
  Hom P Q := { f : P.p ⟶ Q.p // EquivOver f }
  id P := ⟨𝟙 _, fun W _ => by rw [pre_id]; exact id_bij _⟩
  comp f g := ⟨f.val ≫ g.val, fun W hw => by
    rw [pre_comp']; exact comp_bij (g.property W hw) (f.property W hw)⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

def forget (t : IsTerminal B) : Obj B ⥤ Space.{u} where
  obj P := ⟨P.p.left⟩
  map f :=
    let h := (equiv_terminal t f.val).mp f.property
    ⟨f.val.left, components_of_test _ h, h⟩
  map_id _ := Weak.ext rfl
  map_comp _ _ := Weak.ext rfl

def overPoint (t : IsTerminal B) : Space.{u} ⥤ Obj B where
  obj X := ⟨Over.mk (t.from X.s)⟩
  map f := ⟨Over.homMk (Weak.hom f) (t.hom_ext _ _), (equiv_terminal t _).mpr (Weak.test f)⟩
  map_id _ := Subtype.ext (Over.OverMorphism.ext rfl)
  map_comp _ _ := Subtype.ext (Over.OverMorphism.ext rfl)

def evalIso (t : IsTerminal B) : Obj B ≌ Space.{u} :=
  CategoryTheory.Equivalence.mk (forget t) (overPoint t)
    (NatIso.ofComponents (fun P =>
      { hom := ⟨Over.homMk (𝟙 P.p.left) (t.hom_ext _ _), (equiv_terminal t _).mpr
          (Weak.test (𝟙 (forget t |>.obj P)))⟩
        inv := ⟨Over.homMk (𝟙 P.p.left) (t.hom_ext _ _), (equiv_terminal t _).mpr
          (Weak.test (𝟙 (forget t |>.obj P)))⟩
        hom_inv_id := Subtype.ext (Over.OverMorphism.ext (Category.id_comp _))
        inv_hom_id := Subtype.ext (Over.OverMorphism.ext (Category.id_comp _)) })
      (by intro P Q f; apply Subtype.ext; apply Over.OverMorphism.ext
          exact (Category.comp_id f.val.left).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun X => Iso.refl X)
      (by intro X Y f; exact (Category.comp_id f).trans (Category.id_comp _).symm))

abbrev Modules (C D : SSet.{u}) := Obj (Limits.prod C D.op)
abbrev profunctorHom (C D : SSet.{u}) := (free (nerve (Modules C D))).X


abbrev star : SSet.{u} := Δ[0]

def terminalBase : IsTerminal (Limits.prod star.{u} star.op) :=
  let h := stdSimplex.isTerminalObj₀.{u}
  let k : IsTerminal star.{u}.op := IsTerminal.isTerminalObj SSet.opEquivalence.{u}.functor star.{u} h
  IsTerminal.ofUniqueHom (fun Y => Limits.prod.lift (h.from Y) (k.from Y))
    (fun _ _ => Limits.prod.hom_ext (h.hom_ext _ _) (k.hom_ext _ _))

def atPoint : Modules star.{u} star.{u} ≌ Diagrams.{u} :=
  (evalIso terminalBase).trans pointEvaluation.symm

def completion : ZG.{u} ≌ FreeGroupoid (Modules star.{u} star.{u}) :=
  let e := evalIso terminalBase.{u}
  CategoryTheory.Equivalence.mk (FreeGroupoid.map e.inverse) (FreeGroupoid.map e.functor)
    (FreeGroupoid.liftNatIso _ _ (CategoryTheory.Functor.isoWhiskerRight e.counitIso.symm inc))
    (FreeGroupoid.liftNatIso _ _ (CategoryTheory.Functor.isoWhiskerRight e.unitIso.symm
      (FreeGroupoid.of _)))

def pairLoops :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk (X := nerve (Modules star.{u} star.{u}))
      (nerveEquiv.symm ((overPoint terminalBase).obj (discrete.obj ⟨ULift.{u} Bool⟩)))) ≃*
      Multiplicative (ZMod 2) :=
  let x := back.obj ⟨ULift.{u} Bool⟩
  let e := completion.{u}.trans (nerveCompletion _)
  ((e.fullyFaithfulFunctor.mulEquivEnd x).symm.trans
    (permLoops (ULift.{u} Bool)).symm).trans pairGroup

open PresheafKleisli QuasiCore
def embed := discrete.{u} ⋙ overPoint terminalBase
def project := forget terminalBase.{u} ⋙ components

def insert : nerve DiscSpaces.{u} ⟶ profunctorHom star.{u} star.{u} :=
  nerveMap embed ≫ unit _

def toCore : nerve (Modules star.{u} star.{u}) ⟶ (core (nerve DiscSpaces.{u}) : SSet.{u+1}) where
  app n := ↾fun s => ⟨(nerveMap project).app n s, fun _ => invertible (Edge.mk' _)⟩
  naturality _ _ _ := by ext x; rfl

def truncate : profunctorHom star.{u} star.{u} ⟶ nerve DiscSpaces.{u} :=
  (lift (ChosenKan.ofKanComplex (core (nerve DiscSpaces.{u}) : SSet.{u+1}))
    toCore).hom ≫ (core (nerve DiscSpaces.{u})).ι

theorem comparison :
    insert.{u} ≫ truncate = nerveMap (discrete.{u} ⋙ components) := by
  unfold insert truncate
  erw [Category.assoc, ← Category.assoc (unit _), unit_lift]
  rfl

theorem obstruction :
    ¬ EmptyOrContractible (profunctorHom star.{u} star.{u}) := by
  apply not_emptyOrContractible_of_detect truncate
    ((nerve.edgeMk (𝟙 two.{u})).map insert) ((nerve.edgeMk swapTwo.{u}).map insert)
  intro h
  let G := discrete.{u} ⋙ components
  have h1 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp insert truncate G
    comparison (𝟙 two.{u})
  have h2 := KleisliDiscreteComparison.homEquiv_map_nerveMap_comp insert truncate G
    comparison swapTwo.{u}
  have h3 : HEq (G.map (𝟙 two.{u})) (G.map swapTwo.{u}) := h1.symm.trans ((heq_of_eq h).trans h2)
  exact swapTwo_ne_id (G.map_injective (eq_of_heq h3)).symm
end
end NaturalCoherence.SpaceWeakMaps.Covariant
