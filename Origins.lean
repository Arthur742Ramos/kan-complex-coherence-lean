module

public import NaturalCoherence.ReductionLoops
public import NaturalCoherence.FreePointComparison

@[expose] public section

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.Origins
open FreePoint ReductionLoops
noncomputable section
variable (K : NKan) (x : K.Obj)

inductive Generated : K.PathSpace x x → Prop
  | unit : Generated (K.reflPath x)
  | middle {p m q} (t : K.Triangle p m q) : Generated p → Generated q → Generated m
  | last {p m q} (t : K.Triangle p m q) : Generated p → Generated m → Generated q
  | first {p m q} (t : K.Triangle p m q) : Generated m → Generated q → Generated p

theorem nullity {p : K.PathSpace x x} (h : Generated K x p) :
    Nonempty (K.Path2 p (K.reflPath x)) := by
  induction h with
  | unit => exact ⟨K.reflPath2 _⟩
  | @middle p m q t a b u v =>
    obtain ⟨α⟩ := u
    obtain ⟨β⟩ := v
    exact ⟨K.transPath2 (K.trianglePath2 t (K.compTriangle p q))
      (K.transPath2 (K.whiskerRightPath2 α q) (K.transPath2 (K.leftUnitorPath2 q) β))⟩
  | @last p m q t a b u v =>
    obtain ⟨α⟩ := u
    obtain ⟨β⟩ := v
    exact ⟨K.transPath2 (K.symmPath2 (K.leftUnitorPath2 q))
      (K.transPath2 (K.whiskerRightPath2 (K.symmPath2 α) q)
        (K.transPath2 (K.trianglePath2 (K.compTriangle p q) t) β))⟩
  | @first p m q t a b u v =>
    obtain ⟨α⟩ := u
    obtain ⟨β⟩ := v
    exact ⟨K.transPath2 (K.symmPath2 (K.rightUnitorPath2 p))
      (K.transPath2 (K.whiskerLeftPath2 p (K.symmPath2 β))
        (K.transPath2 (K.trianglePath2 (K.compTriangle p q) t) α))⟩

def evaluation (z : Pointing K) : NKan.Hom K0 K where
  map := (FreePoint.ev K z).simplex
  map_face n i s h := (FreePoint.ev K z).face_comm n i h s
  map_degen n i s h := (FreePoint.ev K z).degen_comm n i h s
  map_fill H := ev_strict K z H

theorem evaluates (z : Pointing K) (n : ℕ) :
    mapPath (FreePoint.ev K z) (iter K0 gen n) = iter K ((evaluation K z).obj gen) n :=
  strict K0 gen (evaluation K z) n

theorem uniqueClass (z : Pointing K) (m n : ℕ)
    (w : K0.Path2 (iter K0 gen m) (iter K0 gen n)) :
    evClass K z (iter K0 gen m) (iter K0 gen n) =
      VerticalClasses.ofPath2 K (mapPath2 (FreePoint.ev K z) w) :=
  evClass_eq_mapHom_ofPath2 K z w
end
end NaturalCoherence.Origins
