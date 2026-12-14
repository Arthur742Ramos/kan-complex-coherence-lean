module

public import AutomaticCoherence.EndpointConeNativeGenerators
public import AutomaticCoherence.Compat.NNSimplexBridge
public import NaturalCoherence.QuasiCore

@[expose] public section

open CategoryTheory Opposite SimplexCategory SSet.EndpointCone
namespace NaturalCoherence.ConeIso
open QuasiCore
noncomputable section
variable {T : TopCat.{0}} {n : ℕ}
abbrev S (T : TopCat.{0}) := TopCat.nnToSSet.obj T
abbrev V (T : TopCat.{0}) := (S T).obj (op (mk 0))
def val (a : V T) : T := T.nnToSSetObjEquiv _ a default

theorem pin (a b : V T) (z : (S T).obj (op (mk (n+1)))) :
    (z ∈ (LMapSub (S T) a b).obj (op (mk n))) ↔
    ((T.nnToSSetObjEquiv _ z) (geometricVertex (mk (n+1)) 0) = val a ∧
      ∀ w : (mk n).toTopObj, (T.nnToSSetObjEquiv _ z) (toTopMap (δ (0 : Fin (n+2))) w) = val b) := by
  change ((S T).map (SimplexCategory.const (mk 0) (mk (n+1)) 0).op z = a ∧
    (S T).map (δ (0 : Fin (n+2))).op z = (S T).map (SimplexCategory.const (mk n) (mk 0) 0).op b) ↔ _
  constructor
  · rintro ⟨h,k⟩
    refine ⟨congrArg (fun t => T.nnToSSetObjEquiv (op (mk 0)) t default) h,fun w => ?_⟩
    have e := congrArg (fun t => T.nnToSSetObjEquiv (op (mk n)) t w) k
    exact e.trans (congrArg (T.nnToSSetObjEquiv _ b) (Subsingleton.elim _ _))
  · rintro ⟨h,k⟩
    constructor
    · apply (T.nnToSSetObjEquiv _).injective
      apply ContinuousMap.ext
      intro w
      rw [show w = default from Subsingleton.elim _ _]
      exact h
    · apply (T.nnToSSetObjEquiv _).injective
      apply ContinuousMap.ext
      intro w
      exact (k w).trans (congrArg (T.nnToSSetObjEquiv _ b) (Subsingleton.elim _ _))

def deg (a b : V T) (n : ℕ) :
    (LMap (S T) a b).obj (op (mk n)) ≃ PinnedSimplex n (val a) (val b) :=
  Equiv.subtypeEquiv (T.nnToSSetObjEquiv _) (pin a b)

lemma same {c d : SimplexCategory} (f : c ⟶ d) :
    shiftHom f = coneHom f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  cases i using Fin.cases <;> rfl

def asPinned (a b : V T) :
    LMap (S T) a b ≅ pinchedSingular (val a) (val b) := by
  refine NatIso.ofComponents (fun c => Equiv.toIso (deg a b c.unop.len)) ?_
  intro c d f
  ext z
  apply Subtype.ext
  apply ContinuousMap.ext
  intro w
  change T.nnToSSetObjEquiv _ ((S T).map (shiftHom f.unop).op z.val) w =
    (pinchedPrecomp f.unop (deg a b c.unop.len z)).val w
  rw [same]
  rfl

def iso (a b : V T) :
    LMap (S T) a b ≅ TopCat.toSSet.obj (TopCat.of (_root_.Path (val a) (val b))) :=
  asPinned a b ≪≫ pinchedSingularIso _ _ ≪≫ TopCat.nnToSSetIso.app _
end
end NaturalCoherence.ConeIso
