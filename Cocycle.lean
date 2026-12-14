module

public import Move

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.TripleGauge
open FillerTrees
noncomputable section
variable {K L : Obj}

variable (f : K ⟶ L) {a b : (B K).Obj}
def pasted (t : Tree (B K) a b) : (B K).Path2 (ev 0 t) (ev 2 t) :=
  (B K).transPath2 (kap 0 1 t) (kap 1 2 t)
lemma move_paste (t : Tree (B K) a b) :
    (pasted (move f t)).simplex = (base f).map 2 (pasted t).simplex :=
  (base f).transPath2_map (kap 0 1 t) (kap 1 2 t)
    (kap 0 1 (move f t)) (kap 1 2 (move f t)) rfl (move_kap f 0 1 t) (move_kap f 1 2 t)

abbrev Shell (t : Tree (B K) a b) := (B K).Path3 (pasted t) (kap 0 2 t)
def initial (t : Tree (B K) a b) : Shell t :=
  Classical.choice (kappa_cocycle (F K 0) (F K 1) (F K 2) (F K 0) t)
def push (t : Tree (B K) a b) (w : Shell t) : Shell (move f t) where
  simplex := (base f).map 3 w.simplex
  face0 := by
    rw [← (base f).map_face 2 0 _ (by decide),w.face0]
    change (base f).map 2 ((B K).degen 1 1 ((B K).degen 0 0 b)) =
      (B L).degen 1 1 ((B L).degen 0 0 ((base f).map 0 b))
    rw [(base f).map_degen 1 1 _ (by decide),(base f).map_degen 0 0 _ (by decide)]
  face1 := by rw [← (base f).map_face 2 1 _ (by decide),w.face1,move_kap]
  face2 := by rw [← (base f).map_face 2 2 _ (by decide),w.face2,move_paste]
  face3 := by
    rw [← (base f).map_face 2 3 _ (by decide),w.face3]
    exact ((base f).reflPath2_map (ev 0 t) (ev 0 (move f t)) (move_ev f 0 t)).symm

variable {A : SSet.{0}} {u v : (B (Triple.free A)).Obj}
def witness (t : Tree (B (Triple.free A)) u v) (K : Obj) (x : A ⟶ K.X) :
    Shell (move (Triple.lift K x) t) :=
  push (Triple.lift K x) t (initial t)

theorem strict_cocycle (t : Tree (B (Triple.free A)) u v) (x : A ⟶ K.X) :
    (base f).map 3 (witness t K x).simplex = (witness t L (x ≫ f.hom)).simplex := by
  change (base (Triple.lift K x ≫ f)).map 3 (initial t).simplex =
    (base (Triple.lift L (x ≫ f.hom))).map 3 (initial t).simplex
  rw [Triple.lift_comp_strict]
end
end NaturalCoherence.TripleGauge
