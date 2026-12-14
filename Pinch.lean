module

public import AutomaticCoherence.RealizationUnitOrdinaryHomotopyEquivalence
public import AutomaticCoherence.EndpointConeNativeGenerators
public import NaturalCoherence.QuasiCore

@[expose] public section

open CategoryTheory Opposite SimplexCategory
namespace NaturalCoherence.Pinch
open HigherLambdaModel.Lambda.ExtensionalKan QuasiCore
noncomputable section
variable {X : SSet.{0}}
def fstV (n : ℕ) := SimplexCategory.const (mk 0) (mk n) 0
def term (n : ℕ) := SimplexCategory.const (mk n) (mk 0) 0
theorem vertex (n : ℕ) (s : X.obj (op (mk n))) :
    Pinched.firstVertex (ordinaryNative X) n s = X.map (fstV n).op s := by
  induction n with
  | zero =>
    have e : fstV 0 = 𝟙 _ := by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [e,op_id,X.map_id];rfl
  | succ n ih =>
    change Pinched.firstVertex (ordinaryNative X) n ((ordinaryNative X).face n 1 s) = _
    have e : fstV n ≫ δ (1 : Fin (n+2)) = fstV (n+1) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact Fin.succAbove_ne_zero_zero (a := (1 : Fin (n+2))) (by simp)
    erw [← e,op_comp,FunctorToTypes.map_comp_apply,← ih]
    exact congrArg (Pinched.firstVertex _ n) (ordinaryNative_face X n 1 s)

theorem constant (n : ℕ) (b : X.obj (op (mk 0))) :
    Pinched.constant (ordinaryNative X) b n = X.map (term n).op b := by
  induction n with
  | zero =>
    have e : term 0 = 𝟙 _ := by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [e,op_id,X.map_id];rfl
  | succ n ih =>
    have e : σ (0 : Fin (n+1)) ≫ term n = term (n+1) := by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact @Subsingleton.elim (Fin 1) inferInstance _ _
    change (ordinaryNative X).degen n 0 (Pinched.constant (ordinaryNative X) b n) = _
    erw [ih,← e,op_comp,FunctorToTypes.map_comp_apply]
    exact ordinaryNative_degen X n 0 _

variable (X) (a b : X.obj (op (mk 0)))
abbrev N := Pinched.simplicial (ordinaryNative X) a b
def deg (n : ℕ) : (N X a b).ordinary.obj (op (mk n)) ≃ (LMap X a b).obj (op (mk n)) :=
  ((N X a b).ordinaryDegree n).trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro z
    change (_ ∧ _) ↔ (_ ∧ _)
    change (Pinched.firstVertex (ordinaryNative X) (n+1) z = a ∧
      (ordinaryNative X).face n 0 z = Pinched.constant (ordinaryNative X) b n) ↔
      (X.map (fstV (n+1)).op z = a ∧ X.map (δ (0 : Fin (n+2))).op z = X.map (term n).op b)
    erw [vertex,constant]
    exact and_congr_right fun _ => iff_of_eq (congrArg (· = _) (ordinaryNative_face X n 0 z))))

lemma face (n : ℕ) (i : Fin (n+2)) (s : (N X a b).ordinary.obj (op (mk (n+1)))) :
    deg X a b n ((N X a b).ordinary.map (δ i).op s) =
      (LMap X a b).map (δ i).op (deg X a b (n+1) s) := by
  apply Subtype.ext
  change ((N X a b).ordinaryDegree n _).val = X.map (shiftHom (δ i)).op _
  rw [SimplicialSet.ordinary_face]
  have e : shiftHom (δ i) = δ i.succ := SSet.EndpointCone.coneHom_face i
  rw [e]
  exact (Pinched.face_val _ _ _ _ _ _ (Nat.le_of_lt_succ i.isLt)).trans (ordinaryNative_face X _ i.succ _)

lemma degen (n : ℕ) (i : Fin (n+1)) (s : (N X a b).ordinary.obj (op (mk n))) :
    deg X a b (n+1) ((N X a b).ordinary.map (σ i).op s) =
      (LMap X a b).map (σ i).op (deg X a b n s) := by
  apply Subtype.ext
  change ((N X a b).ordinaryDegree (n+1) _).val = X.map (shiftHom (σ i)).op _
  rw [SimplicialSet.ordinary_degen]
  have e : shiftHom (σ i) = σ i.succ := SSet.EndpointCone.coneHom_degen i
  rw [e]
  exact (Pinched.degen_val _ _ _ _ _ _ (Nat.le_of_lt_succ i.isLt)).trans (ordinaryNative_degen X _ i.succ _)

local instance : SimplexCategoryGenRel.toSimplexCategory.IsEquivalence :=
  SimplexCategoryGenRel.canonical_isEquivalence

lemma nat {c d : SimplexCategory} (f : c ⟶ d) (x : (N X a b).ordinary.obj (op d)) :
    deg X a b c.len ((N X a b).ordinary.map f.op x) =
      (LMap X a b).map f.op (deg X a b d.len x) := by
  induction c using SimplexCategory.rec
  induction d using SimplexCategory.rec
  let F := SimplexCategoryGenRel.toSimplexCategory
  let v : SimplexCategoryGenRel.mk _ ⟶ SimplexCategoryGenRel.mk _ := F.preimage f
  have eq : F.map v=f := F.map_preimage f
  rw [←eq]
  revert x
  let P : MorphismProperty SimplexCategoryGenRel := fun c d w =>
    ∀ x : (N X a b).ordinary.obj (op (F.obj d)),
      deg X a b (F.obj c).len ((N X a b).ordinary.map (F.map w).op x) =
        (LMap X a b).map (F.map w).op (deg X a b (F.obj d).len x)
  have idp {k : ℕ} : P (𝟙 (SimplexCategoryGenRel.mk k)) := by intro x; simp
  have mul {c d e : SimplexCategoryGenRel} (r : c⟶d) (s : d⟶e) (hr : P r) (hs : P s) : P (r≫s) := by
    intro x
    simp only [Functor.map_comp,op_comp,FunctorToTypes.map_comp_apply,ConcreteCategory.comp_apply]
    rw [hr,hs]
  exact SimplexCategoryGenRel.hom_induction P idp
    (fun r i ih => mul r _ ih (face X a b _ i)) (fun r i ih => mul r _ ih (degen X a b _ i)) v

def iso : (N X a b).ordinary ≅ LMap X a b :=
  NatIso.ofComponents (fun c => Equiv.toIso (deg X a b c.unop.len))
    (fun {_ _} g => by ext x; exact nat X a b g.unop x)
end
end NaturalCoherence.Pinch
