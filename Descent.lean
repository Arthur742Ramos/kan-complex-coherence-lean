module

public import Stick

@[expose] public section

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval Topology Topology.Homotopy
namespace NaturalCoherence.Stick
open Geometric Based IntervalExample CoveringLift SingularLoops SingularRelHomotopy
noncomputable section
variable {T : TopCat.{0}} {x : T} {n : ℕ}

abbrev P (x : T) (n : ℕ) := (toSSet.obj T).PtSimplex n (pt x)
abbrev H (x : T) (n : ℕ) := HomotopyClasses (toSSet.obj T) n (pt x)

def loop (f : P x (n+1)) : Ω^ (Fin (n+1)) T x :=
  ⟨(cont f.map).comp ⟨stick _,contStick _⟩,fun t ht =>
    cont_ptSimplex_of_mem_boundary f ((boundary _ t).mpr ht)⟩

def collapse (n : ℕ) : I × Q n → I × D n := fun z => (z.1,stick n z.2)
lemma prodQuot (n : ℕ) : Topology.IsQuotientMap (collapse n) :=
  .of_surjective_continuous (by
    rintro ⟨s,y⟩
    obtain ⟨t,rfl⟩ := surj n y
    exact ⟨(s,t),rfl⟩) (continuous_fst.prodMk ((contStick n).comp continuous_snd))

def st (n : ℕ) : C(Q n,D n) := ⟨stick n,contStick n⟩
def col (n : ℕ) : C(I × Q n,I × D n) := ⟨collapse n,(prodQuot n).continuous⟩
lemma bundle (n : ℕ) : Topology.IsQuotientMap (st n) := quot n
lemma bundleProd (n : ℕ) : Topology.IsQuotientMap (col n) := prodQuot n

lemma fiberwise {t s : Q n} (e : stick n t = stick n s) (p : Ω^ (Fin n) T x) :
    p t = p s := by
  rcases fibres _ _ _ e with rfl|h
  · rfl
  have k := (boundary _ s).mp (e ▸ (boundary _ t).mpr h)
  exact (p.property t h).trans (p.property s k).symm

lemma loop_iff (f g : P x (n+1)) :
    GenLoop.Homotopic (loop f) (loop g) ↔ HomotopyClasses.mk f = HomotopyClasses.mk g := by
  rw [homotopyClasses_mk_eq_mk_iff]
  constructor
  · rintro ⟨F⟩
    have h : Function.FactorsThrough F.toContinuousMap (collapse (n+1)) := by
      rintro ⟨a,t⟩ ⟨b,s⟩ e
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      rcases fibres _ _ _ e with rfl|ht
      · rfl
      have hs := (boundary _ s).mp (e ▸ (boundary _ t).mpr ht)
      exact (F.prop a t ht).trans ((fiberwise e (loop f)).trans (F.prop a s hs).symm)
    let L := (bundleProd (n+1)).lift F.toContinuousMap h
    have hl (a : I) (t : Q (n+1)) : L (a,stick _ t) = F (a,t) :=
      congrFun (congrArg DFunLike.coe ((bundleProd (n+1)).lift_comp F.toContinuousMap h)) (a,t)
    refine ⟨{ toContinuousMap := L
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z; obtain ⟨t,rfl⟩ := surj _ z; exact (hl _ _).trans (F.apply_zero t)
    · intro z; obtain ⟨t,rfl⟩ := surj _ z; exact (hl _ _).trans (F.apply_one t)
    · intro a z hz; obtain ⟨t,rfl⟩ := surj _ z
      exact (hl _ _).trans (F.prop a t ((boundary _ t).mp hz))
  · rintro ⟨F⟩
    exact ⟨{ toFun := fun z => F (z.1,stick _ z.2)
             continuous_toFun := F.continuous.comp (prodQuot _).continuous
             map_zero_left := fun t => F.apply_zero _
             map_one_left := fun t => F.apply_one _
             prop' := fun a t ht => F.prop a _ ((boundary _ t).mpr ht) }⟩

def classify (x : T) (n : ℕ) : H x (n+1) → π_ (n+1) T x :=
  Quot.lift (fun f => ⟦loop f⟧) (fun f g h => Quotient.sound ((loop_iff f g).mpr (Quot.sound h)))

lemma injClass : Function.Injective (classify x n) := by
  intro a b
  induction a using Quot.ind with | _ f =>
  induction b using Quot.ind with | _ g =>
  exact fun e => (loop_iff f g).mp (Quotient.exact e)

lemma ontoClass : Function.Surjective (classify x n) := by
  intro a
  induction a using Quotient.inductionOn with | _ p =>
  have h : Function.FactorsThrough p.val (stick (n+1)) := fun _ _ e => fiberwise e p
  let u := (bundle (n+1)).lift p.val h
  have hu (t : Q (n+1)) : u (stick _ t) = p t :=
    congrFun (congrArg DFunLike.coe ((bundle (n+1)).lift_comp p.val h)) t
  have hu' (z : D (n+1)) (hz : z ∈ boundarySet (n+1)) : u z = x := by
    obtain ⟨t,rfl⟩ := surj _ z
    exact (hu t).trans (p.property t ((boundary _ t).mp hz))
  let f : P x (n+1) := ptSimplexOfδ (simplexOfCont u) fun i =>
    face_simplexOfCont _ _ _ fun z => (hu' _ (map_mem_boundarySet i z)).trans (cont_const x z).symm
  refine ⟨HomotopyClasses.mk f, ?_⟩
  have he : loop f = p := by
    ext t
    change cont (simplexOfCont u) (stick _ t) = p t
    rw [cont_simplexOfCont, hu]
  exact congrArg (fun q : Ω^ (Fin (n+1)) T x => (⟦q⟧ : π_ (n+1) T x)) he

def equiv (x : T) (n : ℕ) : H x (n+1) ≃ π_ (n+1) T x :=
  Equiv.ofBijective (classify x n) ⟨injClass,ontoClass⟩
end
end NaturalCoherence.Stick
