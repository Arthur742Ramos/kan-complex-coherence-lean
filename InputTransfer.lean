module

public import NaturalCoherence.RealObstruction

@[expose] public section

open CategoryTheory Simplicial SSet
namespace NaturalCoherence.RealObstruction
universe u
variable {A : SSet.{u}} {n : ℕ}

noncomputable abbrev R (B : SSet.{u}) := TopCat.toSSet.obj (SSet.toTop.obj B)

noncomputable def extendUnit (A : SSet.{u}) : (free A).X ⟶ R A :=
  (lift (ChosenKan.ofKanComplex (R A)) (sSetTopAdj.unit.app A)).hom

lemma extendsUnit (A : SSet.{u}) : unit A ≫ extendUnit A = sSetTopAdj.unit.app A :=
  unit_lift (ChosenKan.ofKanComplex (R A)) _

noncomputable def retractTop (A : SSet.{u}) : SSet.toTop.obj (free A).X ⟶ SSet.toTop.obj A :=
  (sSetTopAdj.homEquiv _ _).symm (extendUnit A)

lemma sectionTop (A : SSet.{u}) :
    SSet.toTop.map (unit A) ≫ retractTop A = 𝟙 _ := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left, retractTop, Equiv.apply_symm_apply, extendsUnit,
    sSetTopAdj.homEquiv_unit, TopCat.toSSet.map_id]
  exact (Category.comp_id _).symm

lemma agree (A : SSet.{u}) :
    π₀.mk (vtx (extendUnit A ≫ TopCat.toSSet.map (SSet.toTop.map (unit A)))) =
      π₀.mk (vtx (sSetTopAdj.unit.app (free A).X)) := by
  apply mapπ₀_injective_of_rlp _
    (pre_app_rlp_of_anodyne (unit A) (unit_anodyne A))
  simp only [mapπ₀_mk, pre_app_vtx, ← Category.assoc, extendsUnit]
  exact congrArg (fun f => π₀.mk (vtx f)) (sSetTopAdj.unit.naturality (unit A)).symm

theorem input_classes :
    (∀ b : UniformBoundary A (n+1), ∃ ω, IsNaturalFiller b ω) ↔
    ∀ x : (R A) _⦋0⦌, Subsingleton (HomotopyClasses (R A) n x) := by
  rw [← forall_extends_iff_subsingleton]
  constructor
  · intro h b
    have he := (forall_extends_iff_subsingleton (Z := R (free A).X)).mpr
      (all_iff_realized_classes.mp h)
    obtain ⟨s,hs⟩ := he (b ≫ TopCat.toSSet.map (SSet.toTop.map (unit A)))
    exact ⟨s ≫ TopCat.toSSet.map (retractTop A), by
      rw [← Category.assoc, hs, Category.assoc, ← Functor.map_comp, sectionTop,
        TopCat.toSSet.map_id, Category.comp_id]⟩
  · intro h b
    rw [exists_naturalFiller_iff_freelyNull, ← free_unit]
    have e := congrArg (mapπ₀ ((MonoidalClosed.pre b).app _)) (agree A)
    simp only [mapπ₀_mk, pre_app_vtx] at e
    apply FreelyNull.of_π₀_eq e
    rw [← Category.assoc]
    exact ((extends_iff_freelyNull _).mp (h (b ≫ extendUnit A))).comp _
end NaturalCoherence.RealObstruction
