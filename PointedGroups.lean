module

public import Positive

@[expose] public section

open CategoryTheory Simplicial SSet TopCat
open scoped Topology Topology.Homotopy
namespace NaturalCoherence.Pointed
open Stick SplitClasses
noncomputable section
variable {T U : TopCat.{0}} {x : T} {y : U} {n : ℕ}

theorem preserves (f : T ⟶ U) (e : f x = y) (u v : π_ (n+1) T x) :
    induced f e n (u*v) = induced f e n u * induced f e n v := by
  obtain ⟨p,rfl⟩ := (equiv x n).surjective u
  obtain ⟨q,rfl⟩ := (equiv x n).surjective v
  induction p using Quot.ind with | _ p =>
  induction q using Quot.ind with | _ q =>
  obtain ⟨r,⟨m⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last n)
  obtain ⟨k⟩ := sendMul (toSSet.map f) (pt_map f e) m
  erw [← mul m,natural,natural,natural]
  exact mul k

lemma cancel (f : T ⟶ U) (g : U ⟶ T) (e : f x = y) (d : g y = x)
    (h : f ≫ g = 𝟙 T) (z : π_ (n+1) T x) :
    induced g d n (induced f e n z) = z := by
  induction z using Quotient.ind with | _ p =>
  have hp : post g d (post f e p) = p := by
    ext t
    exact congrArg (fun k : T ⟶ T => k (p.val t)) h
  exact congrArg (fun q : Ω^ (Fin (n+1)) T x => (⟦q⟧ : π_ (n+1) T x)) hp

def transport (i : T ≅ U) (e : i.hom x = y) (n : ℕ) :
    π_ (n+1) T x ≃* π_ (n+1) U y :=
  let d : i.inv y = x := by rw [← e];exact i.hom_inv_id_apply x
  { toFun := induced i.hom e n
    invFun := induced i.inv d n
    left_inv := cancel _ _ e d i.hom_inv_id
    right_inv := cancel _ _ d e i.inv_hom_id
    map_mul' := preserves i.hom e }
end
end NaturalCoherence.Pointed
