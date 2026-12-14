module

public import Pinch
public import LeftMap
public import ConeIso
public import Positive

@[expose] public section

open CategoryTheory Simplicial SSet Opposite
namespace NaturalCoherence.Endpoint
open QuasiCore Based HigherLambdaModel.Lambda.ExtensionalKan
noncomputable section
variable {X Y Z : SSet.{0}} (a b : X _⦋0⦌)
lemma preIso {f : Y ⟶ Z} (hf : IsHomotopyEquivalence f) (e : X ≅ Y) :
    IsHomotopyEquivalence (e.hom ≫ f) := by
  obtain ⟨g,⟨l⟩,⟨r⟩⟩ := hf
  refine ⟨g ≫ e.inv,⟨?_⟩,⟨?_⟩⟩
  · have h := l.whisker e.hom e.inv
    simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id] using h
  · rw [Category.assoc,Iso.inv_hom_id_assoc]; exact r

lemma nn [KanComplex X] :
    IsHomotopyEquivalence (LeftMap.map (nnSSetTopAdj.unit.app X) (a := a) (b := b) rfl rfl) := by
  let i := nnSSetTopAdj.unit.app X
  let j := (ordinaryNativeMap i).pinched a b
  let f := Pinch.iso X a b
  let g := Pinch.iso (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)) (i.app _ a) (i.app _ b)
  have he : LeftMap.map i (a := a) (b := b) rfl rfl = f.inv ≫ j.ordinary ≫ g.hom := by
    rw [← cancel_epi f.hom, Iso.hom_inv_id_assoc]
    ext m s
    apply Subtype.ext
    exact (congrArg Subtype.val (j.ordinary_degree m.unop.len s)).symm
  rw [he]
  exact preIso ((realizationUnit_ordinary_endpoint_fixed_comparison X a b).isHomotopyEquivalence.comp_iso g) f.symm

lemma comparison [KanComplex X] :
    IsHomotopyEquivalence (LeftMap.map (sSetTopAdj.unit.app X) (a := a) (b := b) rfl rfl) := by
  let i := nnSSetTopAdj.unit.app X
  let j := sSetTopAdj.unit.app X
  have eq (x : X _⦋0⦌) : (nnSingRealIso X).hom.app _ (i.app _ x) = j.app _ x :=
    congrArg (fun k : X ⟶ RealObstruction.R X => k.app _ x) (sSetTopAdj_unit_app_eq X).symm
  let g := LeftMap.iso (nnSingRealIso X) (eq a) (eq b)
  have e : LeftMap.map j (a := a) (b := b) rfl rfl =
      LeftMap.map i (a := a) (b := b) rfl rfl ≫ g.hom := by
    ext m s
    apply Subtype.ext
    exact congrArg (fun k : X ⟶ RealObstruction.R X => k.app _ s.val) (sSetTopAdj_unit_app_eq X)
  rw [e]
  exact (nn a b).comp_iso g

variable {T : TopCat.{0}}
def pathIso (x y : T) : LMap (TopCat.toSSet.obj T) (Geometric.pt x) (Geometric.pt y) ≅
    TopCat.toSSet.obj (TopCat.of (_root_.Path x y)) := by
  let e := TopCat.nnToSSetIso.app T
  let v (z : T) := e.inv.app _ (Geometric.pt z)
  have h (z : T) : ConeIso.val (v z) = z := rfl
  exact LeftMap.iso e.symm rfl rfl ≪≫ ConeIso.iso (v x) (v y) ≪≫
    eqToIso (by rw [h,h])

def basedPath (x : T) :
    LMap (Stick.K x) (Stick.a x) (Stick.a x) ≅ TopCat.toSSet.obj (TopCat.of (_root_.Path x x)) :=
  LeftMap.basedIso _ ≪≫ pathIso x x
end
end NaturalCoherence.Endpoint
