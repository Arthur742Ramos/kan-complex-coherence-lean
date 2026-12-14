module

public import NaturalCoherence.SpaceZigzags
public import NaturalCoherence.PairSymmetry
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section


open CategoryTheory SSet Simplicial
namespace NaturalCoherence.SpaceWeakMaps
noncomputable section
universe u v
variable (C : Type u) [Category.{v} C]

def edgeFunctor : C ⥤ (nerve C).FundamentalGroupoid where
  obj x := FundamentalGroupoid.mk (X := nerve C) (nerveEquiv.symm x)
  map f := FundamentalGroupoid.homMk (nerve.edgeMk f)
  map_id x := by erw [nerve.edgeMk_id, FundamentalGroupoid.homMk_id]
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact h.homMk_comp.symm

def decode : (nerve C).FundamentalGroupoid ⥤ FreeGroupoid C :=
  FundamentalGroupoid.desc (X := nerve C)
    (fun x => FreeGroupoid.mk (nerveEquiv x))
    (fun e => FreeGroupoid.homMk (nerve.homEquiv e))
    (fun h => by
      change (FreeGroupoid.of C).map _ ≫ (FreeGroupoid.of C).map _ = _
      rw [← Functor.map_comp, nerve.homEquiv_comp h])

abbrev encode := FreeGroupoid.lift (edgeFunctor C)

lemma decode_edge {x y : C} (f : x ⟶ y) :
    (decode C).map (FundamentalGroupoid.homMk (nerve.edgeMk f)) = FreeGroupoid.homMk f := by
  unfold decode
  erw [FundamentalGroupoid.desc_map_homMk, nerve.homEquiv_edgeMk]
  · rfl
lemma round_free : encode C ⋙ decode C = 𝟭 _ := by
  apply FreeGroupoid.lift_unique'
  change (FreeGroupoid.of C ⋙ encode C) ⋙ decode C = FreeGroupoid.of C
  rw [FreeGroupoid.lift_spec]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact decode_edge C f

lemma round_nerve : decode C ⋙ encode C = 𝟭 _ := by
  have h (x : (nerve C) _⦋0⦌) : (decode C ⋙ encode C).obj (FundamentalGroupoid.mk x) =
      (𝟭 _).obj (FundamentalGroupoid.mk x) := by
    obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective x
    rfl
  apply FundamentalGroupoid.functor_ext h
  intro x y e
  obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y,rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f,rfl⟩ := nerve.edgeMk_surjective e
  erw [Functor.comp_map, decode_edge, FreeGroupoid.lift_map_homMk]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

def nerveCompletion : FreeGroupoid C ≌ (nerve C).FundamentalGroupoid :=
  CategoryTheory.Equivalence.mk (encode C) (decode C)
    (eqToIso (round_free C).symm) (eqToIso (round_nerve C))

def classifyingLoops (T : Type u) :
    Equiv.Perm T ≃* CategoryTheory.End (FundamentalGroupoid.mk (X := nerve Space.{u})
      (nerveEquiv.symm (discrete.obj ⟨T⟩))) :=
  (permLoops T).trans ((nerveCompletion Space.{u}).fullyFaithfulFunctor.mulEquivEnd (back.obj ⟨T⟩))

/-- Passing to zigzags preserves evaluation at the two terminal variables. -/
def diagramCompletion : ZG.{u} ≌ FreeGroupoid Diagrams.{u} :=
  CategoryTheory.Equivalence.mk (FreeGroupoid.map pointEvaluation.inverse)
    (FreeGroupoid.map pointEvaluation.functor)
    (FreeGroupoid.liftNatIso _ _ (CategoryTheory.Functor.isoWhiskerRight pointEvaluation.counitIso.symm inc))
    (FreeGroupoid.liftNatIso _ _ (CategoryTheory.Functor.isoWhiskerRight pointEvaluation.unitIso.symm
      (FreeGroupoid.of Diagrams)))

/-- The fundamental group of the classification nerve of weak transformations
at the discrete pair. Both variables of the presheaf diagram are retained. -/
def terminalPairLoops :
    CategoryTheory.End (FundamentalGroupoid.mk (X := nerve Diagrams.{u})
      (nerveEquiv.symm (includeDiscrete.obj ⟨ULift.{u} Bool⟩))) ≃* Multiplicative (ZMod 2) :=
  let x := back.obj ⟨ULift.{u} Bool⟩
  let e := diagramCompletion.{u}.trans (nerveCompletion Diagrams.{u})
  ((e.fullyFaithfulFunctor.mulEquivEnd x).symm.trans
    (permLoops (ULift.{u} Bool)).symm).trans pairGroup

end
end NaturalCoherence.SpaceWeakMaps
