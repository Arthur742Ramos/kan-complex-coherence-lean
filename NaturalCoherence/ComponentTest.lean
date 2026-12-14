module

public import NaturalCoherence.SpaceWeakMaps
public import NaturalCoherence.HomotopyDiagonal

@[expose] public section


open CategoryTheory SSet Simplicial
universe u
namespace NaturalCoherence.SpaceWeakMaps
variable {X Y : SSet.{u}} {T : Type u}

lemma disc_strict {a b : X ⟶ disc T} (e : π₀.mk (vtx a) = π₀.mk (vtx b)) : a = b := by
  have h := HomotopyDiagonal.mapπ₀_eq_of_π₀_eq e
  ext n x
  let θ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have k : a.app _ (X.map θ x) = b.app _ (X.map θ x) :=
    disc_eq_of_π₀_eq (congrFun h (π₀.mk (X.map θ x)))
  rw [a.naturality_apply θ x, b.naturality_apply θ x] at k
  exact k

lemma components_of_test (f : X ⟶ Y)
    (test : ∀ (Z : SSet.{u}) [KanComplex Z],
      Function.Bijective (mapπ₀ ((MonoidalClosed.pre f).app Z))) :
    Function.Bijective (mapπ₀ f) := by
  have ht (T : Type u) : Function.Bijective (mapπ₀ ((MonoidalClosed.pre f).app (disc T))) :=
    @test (discKan T).X (ChosenKan.kanComplex _)
  obtain ⟨c,h⟩ := (ht (π₀ X)).2 (π₀.mk (vtx (toDiscπ₀ X)))
  obtain ⟨v,rfl⟩ := π₀.mk_surjective c
  rw [← vtx_ev v, mapπ₀_mk, pre_app_vtx] at h
  let g := ev v
  have fg : f ≫ g = toDiscπ₀ X := disc_strict h
  have gf : g ≫ discMap (mapπ₀ f) = toDiscπ₀ Y := by
    apply disc_strict
    apply (ht (π₀ Y)).1
    rw [mapπ₀_mk, mapπ₀_mk, pre_app_vtx, pre_app_vtx, ← Category.assoc, fg]
    have nat : toDiscπ₀ X ≫ discMap (mapπ₀ f) = f ≫ toDiscπ₀ Y := by
      ext n x
      exact congrArg (π₀.mk (X := Y)) (f.naturality_apply
        (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
    rw [nat]
  constructor
  · intro a b e
    obtain ⟨a,rfl⟩ := π₀.mk_surjective a
    obtain ⟨b,rfl⟩ := π₀.mk_surjective b
    have h' := disc_eq_of_π₀_eq (congrArg (mapπ₀ g) e)
    change (f ≫ g).app _ a = (f ≫ g).app _ b at h'
    rwa [fg, toDiscπ₀_app_zero, toDiscπ₀_app_zero] at h'
  · intro b
    obtain ⟨b,rfl⟩ := π₀.mk_surjective b
    refine ⟨g.app _ b, ?_⟩
    exact (congrArg (fun a => a.app _ b) gf).trans (toDiscπ₀_app_zero b)

end NaturalCoherence.SpaceWeakMaps
