module

public import TripleMap

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.TripleGauge
open FillerTrees
noncomputable section
variable {K L : Obj}

variable (f : K ⟶ L) {a b : (B K).Obj}
abbrev kap (i j : Fin 3) (t : Tree (B K) a b) := kappa (F K i) (F K j) t
abbrev e (i j : Fin 3) (t : Tree (B K) a b) := (F K i).path (ev j t)
abbrev vcell (i j : Fin 3) (t : Tree (B K) a b) := (F K i).path2 (kap i j t)
variable {c : (B K).Obj}
abbrev wr (i j : Fin 3) (l : Tree (B K) a b) (r : Tree (B K) b c) :=
  (F K i).model.whiskerRightPath2 (vcell i j l) (e i i r)
abbrev wl (i j : Fin 3) (l : Tree (B K) a b) (r : Tree (B K) b c) :=
  (F K i).model.whiskerLeftPath2 (e i j l) (vcell i j r)
abbrev both (i j : Fin 3) (l : Tree (B K) a b) (r : Tree (B K) b c) :=
  (F K i).model.transPath2 (wr i j l r) (wl i j l r)
abbrev last (i j : Fin 3) (l : Tree (B K) a b) (r : Tree (B K) b c) :=
  (F K i).path2 (chi (F K i) (F K j) (ev j l) (ev j r))

theorem move_kap (i j : Fin 3) (t : Tree (B K) a b) :
    (kap i j (move f t)).simplex = (base f).map 2 (kap i j t).simplex := by
  induction t with
  | leaf p => exact (base f).reflPath2_map p ((base f).path p) rfl
  | node l r h k =>
    let l' := move f l
    let r' := move f r
    have m := (strict f i).whiskerRightPath2_map (vcell i j l) (e i i r) (vcell i j l') (e i i r')
      rfl (move_ev f i l) (move_ev f j l) h (move_ev f i r)
    have n := (strict f i).whiskerLeftPath2_map (e i j l) (vcell i j r) (e i j l') (vcell i j r')
      (move_ev f j l) (move_ev f i r) (move_ev f j r) k
    have s := (strict f i).transPath2_map (wr i j l r) (wl i j l r) (wr i j l' r') (wl i j l' r')
      rfl m n
    exact (strict f i).transPath2_map (both i j l r) (last i j l r)
      (both i j l' r') (last i j l' r') rfl s (move_chi f i j l r)
end
end NaturalCoherence.TripleGauge
