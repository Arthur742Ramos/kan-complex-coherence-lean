module

public import LoopAut
public import Contradiction

@[expose] public section

open CategoryTheory SSet Simplicial Opposite
namespace NaturalCoherence.CorePi
open QuasiCore SSet.FundamentalGroupoid PresheafEvaluation Localized
noncomputable section
universe u
variable {Q : SSet.{u+1}} [Q.Quasicategory] (L : SSet.{u} ⥤ Ho Q)
def point : (V Q) _⦋0⦌ :=
  ⟨(L.obj (disc (ULift.{u} Bool))).pt,vertex_mem_core _⟩
def mark : (H Q) _⦋0⦌ := (atPoint Q).inv.app _ (point L)

def changeModel {X Y : SSet.{u+1}} (i : X ≅ Y) (x : X _⦋0⦌) :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk x) ≃*
      CategoryTheory.End (SSet.FundamentalGroupoid.mk (X := Y) (i.hom.app _ x)) :=
  (SSet.Truncated.mapIsoFundamentalGroupoid ((truncation 2).mapIso i)).toEquivalence.fullyFaithfulFunctor.mulEquivEnd
    (SSet.Truncated.FundamentalGroupoid.mk (X := (truncation 2).obj X) x)

def exactGroup [L.IsLocalization weak] :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk (X := H Q) (mark L)) ≃* Multiplicative (ZMod 2) :=
  ((changeModel (atPoint Q).symm (point L)).symm.trans (loopAut (point L))).trans
    (Localized.group L)
end
end NaturalCoherence.CorePi

