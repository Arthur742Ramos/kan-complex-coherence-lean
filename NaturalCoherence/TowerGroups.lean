module

public import NaturalCoherence.ComponentGroups
public import NaturalCoherence.CHPOBridge

@[expose] public section


open CategoryTheory SSet
universe u
namespace NaturalCoherence.CHPOBridge
open QuasiCore CoreComponents

/-- The hypothesis concerns the ambient quasicategory. The homotopy
groups are those of its core, at arbitrary points of its realization. -/
theorem IsHPO.positive_groups {X : SSet.{u}} (h : IsHPO X)
    (p : SSet.toTop.obj (core X : SSet.{u})) (m : ℕ) (hm : 0 < m) :
    Subsingleton (HomotopyGroup (Fin m) (SSet.toTop.obj (core X : SSet.{u})) p) := by
  letI : X.Quasicategory := h.1
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact ComponentGroups.trivial (Fin m) (core_pathComponent_contractibleSpace h.2 p)

/-- The tower consequence is pointwise. No preservation of completeness
by function objects or limits is required. Use some n for a finite stage
and none for the proposed limit. -/
theorem tower_obstruction (L : Option ℕ → SSet.{u}) (i : Option ℕ)
    (h : IsHPO (L i)) (m : ℕ) (hm : 0 < m) :
    ¬ ∃ p : SSet.toTop.obj (core (L i) : SSet.{u}),
      Nontrivial (HomotopyGroup (Fin m) (SSet.toTop.obj (core (L i) : SSet.{u})) p) := by
  rintro ⟨p, ⟨⟨a,b,hne⟩⟩⟩
  exact hne ((h.positive_groups p m hm).elim a b)

end NaturalCoherence.CHPOBridge
