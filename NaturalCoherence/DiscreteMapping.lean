module

public import NaturalCoherence.ComponentTest

@[expose] public section


open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
universe u
namespace NaturalCoherence.SpaceWeakMaps
noncomputable section
variable {T U : Type u}

def constantFamily (n : SimplexCategory) (f : T → U) :
    ((ihom (disc T)).obj (disc U)).obj (Opposite.op n) :=
  yonedaEquiv (curry (fst (disc T) (stdSimplex.obj n) ≫ discMap f))

lemma restrict_constant {n m : SimplexCategory} (θ : m ⟶ n) (f : T → U) :
    ((ihom (disc T)).obj (disc U)).map θ.op (constantFamily n f) =
      constantFamily m f := by
  rw [constantFamily, yonedaEquiv_naturality, ← curry_natural_left]
  simp [constantFamily]

lemma constantFamily_bijective (n : SimplexCategory) :
    Function.Bijective (constantFamily (T := T) (U := U) n) := by
  constructor
  · intro f g h
    have e := congrArg (fun x => ((ihom (disc T)).obj (disc U)).map
      (SimplexCategory.const ⦋0⦌ n 0).op x) h
    rw [restrict_constant, restrict_constant] at e
    have a : discMap f = discMap g := (vtxEquiv _ _).injective e
    exact funext (fun t => congrArg (fun k => k.app (Opposite.op ⦋0⦌) t) a)
  · intro s
    let F := uncurry (yonedaEquiv.symm s)
    let j (t : T) := CartesianMonoidalCategory.lift
      (discConst (stdSimplex.obj n) t) (𝟙 _)
    let f (t : T) : U := yonedaEquiv (j t ≫ F)
    have h : F = fst _ _ ≫ discMap f := by
      ext m x
      have k : j x.1 ≫ F = discConst _ (f x.1) := by
        rw [← yonedaEquiv.symm_apply_apply (j x.1 ≫ F)]; rfl
      exact congrArg (fun g => g.app m x.2) k
    refine ⟨f, ?_⟩
    unfold constantFamily
    rw [← h]
    simp [F]

def discreteMappingIso (T U : Type u) :
    disc (T → U) ≅ (ihom (disc T)).obj (disc U) :=
  NatIso.ofComponents (fun n => (Equiv.ofBijective _ (constantFamily_bijective
    (T := T) (U := U) n.unop)).toIso) (by
      intro m n θ
      ext f
      exact (restrict_constant θ.unop f).symm)

/-- The union of components of the simplicial mapping space consisting of
weak equivalences, specified by requiring every vertex to pass the Kan tests. -/
def equivalences (X Y : SSet.{u}) : ((ihom X).obj Y).Subcomplex where
  obj n := {s | ∀ θ : ⦋0⦌ ⟶ n.unop, ∃ f : Weak ⟨X⟩ ⟨Y⟩,
    f.hom = ev (((ihom X).obj Y).map θ.op s)}
  map {m n} φ s hs θ := by
    have h := hs (θ ≫ φ.unop)
    rw [← Functor.map_comp_apply]
    exact h

lemma weak_disc_iff (f : T → U) :
    (∃ w : Weak ⟨disc T⟩ ⟨disc U⟩, w.hom = discMap f) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨w,e⟩
    have a := w.components
    rw [e] at a
    constructor
    · intro x y h
      apply disc_eq_of_π₀_eq (T := T) (t := x) (t' := y)
      apply a.1
      exact congrArg (fun u => π₀.mk (X := disc U) u) h
    · intro y
      obtain ⟨c,h⟩ := a.2 (π₀.mk (X := disc U) y)
      obtain ⟨x,rfl⟩ := π₀.mk_surjective c
      exact ⟨x, disc_eq_of_π₀_eq h⟩
  · intro h
    let e := Equiv.ofBijective f h
    exact ⟨weakIso (discMap f) (discMap e.symm)
      (by ext n x; exact e.symm_apply_apply x)
      (by ext n x; exact e.apply_symm_apply x), rfl⟩

def permFamily (n : SimplexCategory) (e : Equiv.Perm T) :
    (equivalences (disc T) (disc T) : SSet.{u}).obj (Opposite.op n) :=
  ⟨constantFamily n (⇑e), fun θ => by
    rw [restrict_constant]
    change ∃ w : Weak ⟨disc T⟩ ⟨disc T⟩, w.hom = ev (vtx (discMap e))
    rw [ev_vtx]
    exact (weak_disc_iff _).2 e.bijective⟩

lemma permFamily_bijective (n : SimplexCategory) :
    Function.Bijective (permFamily (T := T) n) := by
  constructor
  · intro e f h
    exact Equiv.ext (congrFun ((constantFamily_bijective n).1
      (congrArg Subtype.val h : constantFamily n (⇑e) = constantFamily n (⇑f))))
  · rintro ⟨s,h⟩
    obtain ⟨f,rfl⟩ := (constantFamily_bijective n).2 s
    have k := h (SimplexCategory.const ⦋0⦌ n 0)
    rw [restrict_constant] at k
    change ∃ w : Weak ⟨disc T⟩ ⟨disc T⟩, w.hom = ev (vtx (discMap f)) at k
    rw [ev_vtx, weak_disc_iff] at k
    exact ⟨Equiv.ofBijective f k, Subtype.ext rfl⟩

set_option maxHeartbeats 800000 in
def discreteEquivalencesIso (T : Type u) :
    disc (Equiv.Perm T) ≅ (equivalences (disc T) (disc T) : SSet.{u}) :=
  NatIso.ofComponents (fun n => (Equiv.ofBijective _ (permFamily_bijective
    (T := T) n.unop)).toIso) (by
      intro m n θ
      apply ConcreteCategory.hom_ext
      intro e
      change Equiv.Perm T at e
      exact Subtype.ext (restrict_constant θ.unop (⇑e)).symm)

end
end NaturalCoherence.SpaceWeakMaps
