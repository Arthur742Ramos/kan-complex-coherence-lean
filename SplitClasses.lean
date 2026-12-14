module

public import InputTransfer
public import AutomaticCoherence.RealizationUnitFaithfulSimplex

@[expose] public section

open CategoryTheory Simplicial SSet
namespace NaturalCoherence.SplitClasses
open Based RealObstruction HomotopyDiagonal
noncomputable section
universe u
variable {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {n : ℕ}

def send (i : X ⟶ Y) (h : i.app _ x = y) (f : X.PtSimplex (n+1) x) : Y.PtSimplex (n+1) y :=
  ptSimplexOfδ (f.map ≫ i) (fun j => by rw [← Category.assoc,PtSimplex.δ_map,const_comp,h])

def act (i : X ⟶ Y) (h : i.app _ x = y) (n : ℕ) :
    HomotopyClasses X (n+1) x → HomotopyClasses Y (n+1) y :=
  Quot.map (send i h) (by
    subst y
    exact fun _ _ ⟨r⟩ => ⟨pushRel i r⟩)

def faces (f g : X.PtSimplex (n+1) x) (i : Fin (n+3)) : Δ[n+1] ⟶ X :=
  if i = 0 then f.map else if i = (0 : Fin (n+2)).succ then g.map else const x

lemma compatible (f g : X.PtSimplex (n+1) x) : boundary.IsCompatible (faces f g) := by
  intro j k _
  unfold faces
  split_ifs <;> simp only [PtSimplex.δ_map, comp_const]

def shell (f g : X.PtSimplex (n+1) x) := (compatible f g).desc

lemma extend (f g : X.PtSimplex (n+1) x) :
    (∃ s : Δ[n+2] ⟶ X, ∂Δ[n+2].ι ≫ s = shell f g) ↔ Nonempty (PtSimplex.RelStruct₀ f g) := by
  constructor
  · rintro ⟨s,hs⟩
    have e (j : Fin (n+3)) : stdSimplex.δ j ≫ s = faces f g j := by
      rw [← boundary.ι_ι,Category.assoc,hs,shell,boundary.IsCompatible.ι_desc]
    exact ⟨{ map := s
             δ_castSucc_map := by rw [e]; simp [faces]
             δ_succ_map := by rw [e]; simp [faces]
             δ_map_of_lt := fun j hj => absurd hj (by simp)
             δ_map_of_gt := fun j hj => by rw [e]; rw [faces,if_neg (Fin.ne_zero_of_lt hj),if_neg (ne_of_gt hj)] }⟩
  · rintro ⟨r⟩
    refine ⟨r.map,boundary.hom_ext fun j => ?_⟩
    rw [← Category.assoc,boundary.ι_ι,shell,boundary.IsCompatible.ι_desc,faces]
    split_ifs with h k
    · subst j; exact r.δ_castSucc_map
    · subst j; exact r.δ_succ_map
    · apply r.δ_map_of_gt
      simp only [Fin.ext_iff,Fin.lt_def,Fin.val_succ,Fin.val_zero] at *
      omega

lemma reflect [KanComplex X] (e : X ⟶ X) (he : π₀.mk (vtx e) = π₀.mk (vtx (𝟙 X)))
    (f g : X.PtSimplex (n+1) x) (h : f.map ≫ e = g.map ≫ e) :
    HomotopyClasses.mk f = HomotopyClasses.mk g := by
  have eq : shell f g ≫ e = shell (pushPt e g) (pushPt e g) := by
    apply boundary.hom_ext
    intro j
    rw [← Category.assoc,shell,shell,boundary.IsCompatible.ι_desc,boundary.IsCompatible.ι_desc]
    unfold faces
    split_ifs
    · exact h
    · rfl
    · exact const_comp _ _
  have t := congrArg (mapπ₀ ((MonoidalClosed.pre (shell f g)).app X)) he
  simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id] at t
  apply Quot.sound
  rw [← extend, extends_iff_freelyNull]
  apply FreelyNull.of_π₀_eq t
  rw [eq, ← extends_iff_freelyNull, extend]
  exact ⟨PtSimplex.RelStruct.refl _ _⟩

lemma split [KanComplex X] (i : X ⟶ Y) [Mono i]
    (h : ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (i ≫ g) (𝟙 X)) ∧
       Nonempty (SSet.Homotopy (g ≫ i) (𝟙 Y))) :
    ∃ r : Y ⟶ X, i ≫ r = 𝟙 X ∧ π₀.mk (vtx (r ≫ i)) = π₀.mk (vtx (𝟙 Y)) := by
  obtain ⟨g,⟨l⟩,⟨k⟩⟩ := h
  obtain ⟨r,a,b⟩ := homotopy_extension i g _ (π₀_eq_of_homotopy l)
  have c := congrArg (mapπ₀ ((ihom Y).map i)) b
  simp only [mapπ₀_mk,ihom_map_vtx] at c
  exact ⟨r,a,c.trans (π₀_eq_of_homotopy k)⟩

lemma bij [KanComplex Y] (i : X ⟶ Y) (h : i.app _ x = y) (r : Y ⟶ X)
    (a : i ≫ r = 𝟙 X) (b : π₀.mk (vtx (r ≫ i)) = π₀.mk (vtx (𝟙 Y))) :
    Function.Bijective (act i h n) := by
  have hy : r.app _ y = x := by rw [← h]; exact congrArg (fun k : X ⟶ X => k.app _ x) a
  constructor
  · apply Function.LeftInverse.injective (g := act r hy n)
    intro c
    induction c using Quot.ind with | _ f =>
    apply congrArg (HomotopyClasses.mk (Z := X) (x := x) (n := n+1))
    apply RelativeMorphism.ext
    change (f.map ≫ i) ≫ r = f.map
    rw [Category.assoc,a,Category.comp_id]
  · intro c
    induction c using Quot.ind with | _ f =>
    refine ⟨HomotopyClasses.mk (send r hy f),reflect (r ≫ i) b (send i h (send r hy f)) f ?_⟩
    change ((f.map ≫ r) ≫ i) ≫ r ≫ i = f.map ≫ r ≫ i
    simp only [Category.assoc,← Category.assoc i r i,a,Category.id_comp]

lemma unitBij [KanComplex X] {y' : (R X) _⦋0⦌} (h : (sSetTopAdj.unit.app X).app _ x = y') :
    Function.Bijective (act (sSetTopAdj.unit.app X) h n) := by
  have : Mono (sSetTopAdj.unit.app X) := by
    rw [SSet.sSetTopAdj_unit_app_eq]
    have := SSet.realizationUnit_mono X
    infer_instance
  obtain ⟨r,a,b⟩ := split _ (AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence X)
  exact bij (Y := R X) _ h r a b
end
end NaturalCoherence.SplitClasses
