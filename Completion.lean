module

public import HoSquare

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed
namespace NaturalCoherence.PiTransfer
open HomotopyDiagonal
noncomputable section
universe u
variable {X : SSet.{u}} {G : Type u} [Groupoid.{u} G]
open QuasiCore
lemma invertible {C : Type u} [Groupoid.{u} C]
    {a b : (nerve C) _⦋0⦌} (e : (nerve C).Edge a b) : Nonempty e.InvStruct := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)
  obtain ⟨k⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)
  rw [nerve.edgeMk_id] at h k
  exact ⟨⟨nerve.edgeMk (inv f), h, k⟩⟩

def coreIso (G : Type u) [Groupoid.{u} G] : (core (nerve G) : SSet.{u}) ≅ nerve G where
  hom := (core (nerve G)).ι
  inv := { app := fun _ => ↾fun s => ⟨s,fun _ => invertible (Edge.mk' _)⟩
           naturality := by intros; ext x; rfl }
  hom_inv_id := by ext x y; rfl
  inv_hom_id := by ext x y; rfl

open modelCategoryQuillen in
instance nerveKan : KanComplex (nerve G) :=
  HomotopicalAlgebra.isFibrant_of_fibration (coreIso G).inv

abbrev i (X : SSet.{u}) := mapHomotopyCategory (unit X)
def extend (F : X.HomotopyCategory ⥤ G) : (free X).X.HomotopyCategory ⥤ G :=
  decode (lift (ChosenKan.ofKanComplex (nerve G)) (encode F)).hom

lemma extend_spec (F : X.HomotopyCategory ⥤ G) : i X ⋙ extend F = F := by
  unfold i extend
  erw [← decode_comp (unit X) (G := G) (lift (ChosenKan.ofKanComplex (nerve G)) (encode F)).hom, unit_lift, decode_encode]

lemma encode_comp {Y : SSet.{u}} (j : X ⟶ Y) (F : Y.HomotopyCategory ⥤ G) :
    j ≫ encode F = encode (mapHomotopyCategory j ⋙ F) := by
  unfold encode
  exact (nerveAdjunction.homEquiv_naturality_left j F.toCatHom).symm

def unique (F H : (free X).X.HomotopyCategory ⥤ G) (he : i X ⋙ F = i X ⋙ H) :
    F ≅ H := by
  have h : π₀.mk (vtx (encode F)) = π₀.mk (vtx (encode H)) := by
    apply mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne (unit X) (unit_anodyne X))
    simp only [mapπ₀_mk,pre_app_vtx,encode_comp]
    exact congrArg (fun k => π₀.mk (vtx (encode (X := X) (G := G) k))) he
  have a := homIso (homotopyOfEdge (Classical.choice (nonempty_edge_of_π₀_eq h)))
  rw [decode_encode,decode_encode] at a
  exact a

abbrev P (X : SSet.{u}) := FreeGroupoid X.HomotopyCategory
abbrev inc (X : SSet.{u}) := FreeGroupoid.of X.HomotopyCategory
abbrev push (X : SSet.{u}) := FreeGroupoid.map (i X)
abbrev pull (X : SSet.{u}) := FreeGroupoid.lift (extend (X := X) (inc X))

lemma left (X : SSet.{u}) : push X ⋙ pull X = 𝟭 _ := by
  apply FreeGroupoid.lift_unique'
  change i X ⋙ (inc (free X).X ⋙ pull X) = inc X
  unfold inc pull
  rw [FreeGroupoid.lift_spec, extend_spec]
def right (X : SSet.{u}) : pull X ⋙ push X ≅ 𝟭 _ :=
  FreeGroupoid.liftNatIso _ _ (unique (X := X) _ _ (by
    rw [← Functor.assoc (FreeGroupoid.of _) (pull X)]
    unfold pull
    rw [FreeGroupoid.lift_spec]
    change (i X ⋙ extend (X := X) (inc X)) ⋙ push X = i X ⋙ inc (free X).X
    rw [extend_spec]; rfl))

def completion (X : SSet.{u}) : P X ≌ P (free X).X :=
  CategoryTheory.Equivalence.mk (push X) (pull X) (eqToIso (left X).symm) (right X)
end
end NaturalCoherence.PiTransfer
