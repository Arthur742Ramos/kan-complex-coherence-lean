module

public import PairSimple
public import Perms

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
open QuasiCore
variable {T : Type u}

open PresheafEvaluation PresheafKleisli
def vert : ULift.{u+1} (Equiv.Perm T) ≃ (M T) _⦋0⦌ :=
  (Equiv.ulift.trans (Equiv.ofBijective perm bij)).trans (lmapZeroEquivEdge (w T) (w T)).symm

def loopIso (T : Type u) : disc (ULift.{u+1} (Equiv.Perm T)) ≅ M T :=
  let e : disc (ULift.{u+1} (Equiv.Perm T)) ≅ disc ((M T) _⦋0⦌) :=
    NatIso.ofComponents (fun _ => (vert (T := T)).toIso) (by intros; rfl)
  e ≪≫ PiTransfer.discreteOfFirst first

def loopClasses (T : Type u) : Equiv.Perm T ≃ π₀ (M T) :=
  (Equiv.ulift.symm.trans (discretePi _)).trans (π₀Functor.mapIso (loopIso T)).toEquiv

lemma onVert (f : Equiv.Perm T) :
    loopClasses T f = π₀.mk ((lmapZeroEquivEdge (w T) (w T)).symm (perm f)) := by
  change π₀.mk ((HomotopyDiagonal.discTo (X := M T) id).app (op ⦋0⦌) (vert (ULift.up f))) = _
  rw [HomotopyDiagonal.discTo_app_zero]
  rfl

abbrev kl := homSpace Δ[0] Δ[0] Q.{u}
def marked (T : Type u) : kl.{u} _⦋0⦌ := (atPoint Q).inv.app _ (w T)
theorem obstruction : ¬ EmptyOrContractible kl.{u} := by
  rintro (he|hc)
  · exact he.false (marked (ULift.{u} Bool))
  let i := atPoint Q.{u}
  let s : Equiv.Perm (ULift.{u} Bool) := autTwoEquiv swapTwo
  obtain ⟨t⟩ := exists_compStruct_id hc ((perm (1 : Equiv.Perm (ULift.{u} Bool))).map i.inv)
    ((perm s).map i.inv)
  have c := t.map i.hom
  rw [Edge.map_id] at c
  have e : Nonempty (Edge.CompStruct ((perm 1).map (i.inv ≫ i.hom))
      (Edge.id _) ((perm s).map (i.inv ≫ i.hom))) := ⟨c⟩
  rw [i.inv_hom_id] at e
  have hid : Edge.id (w (ULift.{u} Bool)) = perm 1 := by
    apply Edge.ext; apply Subtype.ext
    exact (congrArg (fun t => t.edge) (code_id (T := ULift.{u} Bool))).symm
  erw [hid] at e
  have h := (mul (f := 1) (g := 1) (h := s)).mp e
  apply swapTwo_ne_id
  apply autTwoEquiv.injective
  exact h.symm.trans (one_mul _)

end
end NaturalCoherence.Actual

