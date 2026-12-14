module

public import NaturalCoherence.LambdaKanBridge

@[expose] public section


/-! Comparison classes in the full coproduct over denotations, including vertical composition. -/
namespace NaturalCoherence.LambdaKan
open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open NaturalCoherence.Lambda
noncomputable section

variable (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d) (d : TM)
variable {u v : (KA2c (A d) (c d)).Obj} (p : (KA2c (A d) (c d)).PathSpace u v)

abbrev FibreCell := (TKan A c).Path2 ((ι (fun i => KA2c (A i) (c i)) d).path p) ((ι (fun i => KA2c (A i) (c i)) d).path p)

def label (w : FibreCell A c d p) : A d :=
  KA2c.val (Classical.choose (path2_of_iota d w)).simplex

lemma label_inclusion (a : (KA2c (A d) (c d)).Path2 p p) :
    label A c d p ((ι (fun i => KA2c (A i) (c i)) d).path2 a) = KA2c.val a.simplex := by
  let j := ι (fun i => KA2c (A i) (c i)) d
  let b := Classical.choose (path2_of_iota d (j.path2 a))
  have h : j.path2 b = j.path2 a := Classical.choose_spec (path2_of_iota d (j.path2 a))
  exact (KA2c.nonempty_path3_iff b a).1 ((nonempty_path3_iota_iff (K := fun i => KA2c (A i) (c i)) d b a).1
    (by rw [h]; exact ⟨(TKan A c).reflPath3 _⟩))

theorem label_iff (w w' : FibreCell A c d p) :
    Nonempty ((TKan A c).Path3 w w') ↔ label A c d p w = label A c d p w' := by
  obtain ⟨a,rfl⟩ := path2_of_iota d w
  obtain ⟨b,rfl⟩ := path2_of_iota d w'
  rw [label_inclusion, label_inclusion, nonempty_path3_iota_iff, KA2c.nonempty_path3_iff]

/-- Every comparison class in the coproduct is accounted for, for each
family of abelian groups and each term denotation. -/
def fibreClasses :
    Quot (fun w w' : FibreCell A c d p => Nonempty ((TKan A c).Path3 w w')) ≃ A d where
  toFun := Quot.lift (label A c d p) (fun w w' => (label_iff A c d p w w').1)
  invFun a := Quot.mk _ ((ι (fun i => KA2c (A i) (c i)) d).path2 (KA2c.mkPath2 p p a))
  left_inv w := by
    induction w using Quot.inductionOn with | _ w =>
    apply Quot.sound
    apply (label_iff A c d p _ _).2
    rw [label_inclusion, KA2c.val_mkPath2]
  right_inv a := by
    change label A c d p ((ι (fun i => KA2c (A i) (c i)) d).path2 (KA2c.mkPath2 p p a)) = a
    rw [label_inclusion, KA2c.val_mkPath2]

theorem label_zero :
    label A c d p ((TKan A c).reflPath2 ((ι (fun i => KA2c (A i) (c i)) d).path p)) = 0 := by
  rw [← NKan.Hom.path2_refl, label_inclusion, KA2c.val_reflPath2]

theorem label_add (w w' : FibreCell A c d p) :
    label A c d p ((TKan A c).transPath2 w w') = label A c d p w + label A c d p w' := by
  obtain ⟨a,rfl⟩ := path2_of_iota d w
  obtain ⟨b,rfl⟩ := path2_of_iota d w'
  let j := ι (fun i => KA2c (A i) (c i)) d
  have h : (TKan A c).transPath2 (j.path2 a) (j.path2 b) = j.path2 ((KA2c (A d) (c d)).transPath2 a b) := by
    exact NKan.path2_ext (j.transPath2_map a b _ _ rfl rfl rfl)
  rw [h, label_inclusion, label_inclusion, label_inclusion, KA2c.val_transPath2]

end
end NaturalCoherence.LambdaKan
