module

public import Completion

@[expose] public section

open CategoryTheory SSet Simplicial
namespace NaturalCoherence.PiTransfer
noncomputable section
universe u
def groupoids (X : SSet.{u}) : X.FundamentalGroupoid ≌ (free X).X.FundamentalGroupoid :=
  (Truncated.FundamentalGroupoid.equivalenceFreeGroupoid ((truncation 2).obj X)).trans
    ((completion X).trans
      (Truncated.FundamentalGroupoid.equivalenceFreeGroupoid ((truncation 2).obj (free X).X)).symm)
def loops {X : SSet.{u}} (x : X _⦋0⦌) :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk x) ≃*
      CategoryTheory.End (SSet.FundamentalGroupoid.mk ((unit X).app _ x)) :=
  (groupoids X).fullyFaithfulFunctor.mulEquivEnd (SSet.FundamentalGroupoid.mk x)
open SpaceWeakMaps SpaceWeakMaps.Covariant
def afterReplacement :
    CategoryTheory.End (SSet.FundamentalGroupoid.mk (X := profunctorHom star.{u} star.{u})
      ((unit (nerve (Modules star.{u} star.{u}))).app _
        (nerveEquiv.symm ((overPoint terminalBase).obj (discrete.obj ⟨ULift.{u} Bool⟩))))) ≃*
      Multiplicative (ZMod 2) :=
  (loops (X := nerve (Modules star.{u} star.{u}))
    (nerveEquiv.symm ((overPoint terminalBase).obj (discrete.obj ⟨ULift.{u} Bool⟩)))).symm.trans pairLoops
end
end NaturalCoherence.PiTransfer
