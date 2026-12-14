module

public import NaturalCoherence.Triple
public import NaturalCoherence.Recipes
public import Gauge

@[expose] public section

open CategoryTheory HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
namespace NaturalCoherence.TripleGauge
open FillerTrees
noncomputable section
abbrev Obj := Triple.ChosenKan.{0}
variable {K L : Obj}

def one (K : Obj) (i : Fin 3) : NaturalCoherence.ChosenKan.{0} :=
  ⟨K.X,K.fill i,K.fill_spec i⟩
def onemap (f : K ⟶ L) (i : Fin 3) : one K i ⟶ one L i := ⟨f.hom, f.strict i⟩
abbrev B (K : Obj) := (one K 0).toNKan
def F (K : Obj) (i : Fin 3) : NewFillers (B K) :=
  ⟨((one K i).toNKan).fill,((one K i).toNKan).fill_spec⟩
def strict (f : K ⟶ L) (i : Fin 3) : NKan.Hom (F K i).model (F L i).model :=
  NaturalCoherence.ChosenKan.Hom.toN (onemap f i)
abbrev base (f : K ⟶ L) : NKan.Hom (B K) (B L) :=
  NaturalCoherence.ChosenKan.Hom.toN (onemap f 0)

variable (f : K ⟶ L) {a b : (B K).Obj}
def move : ∀ {a b : (B K).Obj}, Tree (B K) a b →
    Tree (B L) ((base f).obj a) ((base f).obj b)
  | _,_,.leaf p => .leaf ((base f).path p)
  | _,_,.node l r => .node (move l) (move r)
abbrev ev (i : Fin 3) (t : Tree (B K) a b) := FillerTrees.eval (F K i) t
lemma move_ev (i : Fin 3) (t : Tree (B K) a b) :
    (ev i (move f t)).simplex = (base f).map 1 (ev i t).simplex := by
  induction t with
  | leaf p => rfl
  | node l r h k =>
    exact (strict f i).compPath_map ((F K i).path (ev i l)) ((F K i).path (ev i r))
      ((F L i).path (ev i (move f l))) ((F L i).path (ev i (move f r))) h k

lemma move_chi (i j : Fin 3) {c : (B K).Obj} (l : Tree (B K) a b) (r : Tree (B K) b c) :
    (chi (F L i) (F L j) (ev j (move f l)) (ev j (move f r))).simplex =
      (base f).map 2 (chi (F K i) (F K j) (ev j l) (ev j r)).simplex := by
  let p := ev j l
  let q := ev j r
  let p' := ev j (move f l)
  let q' := ev j (move f r)
  have m (k : Fin 3) := (strict f k).compTriangle_map ((F K k).path p) ((F K k).path q)
    ((F L k).path p') ((F L k).path q') (move_ev f j l) (move_ev f j r)
  exact (strict f i).trianglePath2_map
    ((F K i).triangle (triangle (F K i) p q)) ((F K i).triangle (triangle (F K j) p q))
    ((F L i).triangle (triangle (F L i) p' q')) ((F L i).triangle (triangle (F L j) p' q'))
    (move_ev f j r) (m i) (m j)
end
end NaturalCoherence.TripleGauge
