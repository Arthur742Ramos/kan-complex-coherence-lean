module

public import FullPair

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open scoped MonoidalClosed
namespace NaturalCoherence.Actual
open SpaceWeakMaps SimplicialThickening
noncomputable section
universe u
variable {n : ℕ}
open QuasiCore
variable {T : Type u}
abbrev V := (core Q.{u} : SSet.{u+1})
abbrev w (T : Type u) : V.{u} _⦋0⦌ := ⟨v T,vertex_mem_core _⟩
abbrev M (T : Type u) := LMap V (w T) (w T)

def endMap (f : T → T) : D T ⟶ D T := ObjectProperty.homMk (discMap f)
lemma endOnto (g : D T ⟶ D T) : ∃ f : T → T, g = endMap f := by
  refine ⟨fun x => g.hom.app (op ⦋0⦌) x, ?_⟩
  apply Kan.ι.map_injective
  ext n x
  exact (g.hom.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm

def code (f : T → T) : Q.Edge (v T) (v T) := (nerve.edgeMk (endMap f)).map embed
lemma code_inj : Function.Injective (code (T := T)) := by
  intro f g h
  have e : nerve.edgeMk (endMap f) = nerve.edgeMk (endMap g) :=
    Edge.ext (inject (op ⦋1⦌) (congrArg (fun e => e.edge) h))
  have k := congrArg (fun x => nerve.homEquiv x) e
  erw [nerve.homEquiv_edgeMk,nerve.homEquiv_edgeMk] at k
  exact funext (fun x => congrArg (fun t : D T ⟶ D T => t.hom.app (op ⦋0⦌) x) k)
lemma code_onto : Function.Surjective (code (T := T)) := by
  intro e
  obtain ⟨f,rfl⟩ := edgeLift e
  obtain ⟨g,rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨h,rfl⟩ := endOnto g
  exact ⟨h,rfl⟩

lemma code_id : code (id : T → T) = Edge.id (v T) := by
  change (nerve.edgeMk (𝟙 (D T))).map embed = _
  erw [nerve.edgeMk_id,Edge.map_id]

lemma law {f g h : T → T} : Nonempty (Edge.CompStruct (code f) (code g) (code h)) ↔ g ∘ f = h := by
  constructor
  · rintro ⟨t⟩
    have k := (nerve.nonempty_compStruct_iff (endMap f) (endMap g) (endMap h)).mp (compLift t)
    exact funext (fun x => congrArg (fun l : D T ⟶ D T => l.hom.app (op ⦋0⦌) x) k)
  · rintro rfl
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (endMap f) (endMap g) (endMap (g ∘ f))).mpr rfl
    exact ⟨t.map embed⟩

lemma reversible {f : T → T} (t : Edge.InvStruct (code f)) : Function.Bijective f := by
  obtain ⟨g,hg⟩ := code_onto t.inv
  have a := t.homInvId
  have b := t.invHomId
  rw [← hg,← code_id] at a b
  exact Function.bijective_iff_has_inverse.mpr ⟨g,fun x => congrFun (law.mp ⟨a⟩) x,
    fun x => congrFun (law.mp ⟨b⟩) x⟩

end
end NaturalCoherence.Actual

