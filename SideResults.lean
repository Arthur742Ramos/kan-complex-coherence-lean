module
public import PaperDefinitions
public import NaturalCoherence.TermImage
import AllProofs

/-! Library results proved in this repository that are *not* Comparator targets of the
focused submission. They were Comparator targets of an earlier 27-target packet; their
statements and proofs are kept here verbatim and are still built by `lake build`, but
`comparator.json` does not select them and the submission makes no claim about them. -/

public section
noncomputable section
open CategoryTheory Limits Simplicial SSet Opposite MonoidalClosed
open MonoidalCategory CartesianMonoidalCategory
open scoped Topology Topology.Homotopy
universe u
namespace Paper
open NaturalCoherence.Lambda
open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.Term
theorem ordinary {A B : SSet.{u}} (i : A ⟶ B) :
    Extends A B i ↔ ∃ r : B ⟶ A, i ≫ r = 𝟙 A := by
  rw [← NaturalCoherence.ordinary_extension_iff i]
  exact ⟨fun ⟨w,h,e⟩ => ⟨⟨w,h⟩,e⟩, fun ⟨w,e⟩ => ⟨w.op,w.nat,e⟩⟩

/-- R35. No extensionality or nonemptiness assumption. -/
theorem full (X : Type u) :
    (∃ (F : X → X → X) (G : (X → X) → X), ∀ f, F (G f) = f) ↔ Nonempty (Unique X) := by
  rw [← NaturalCoherence.Lambda.nonempty_fullRetract_iff]
  exact ⟨fun ⟨f,g,h⟩ => ⟨⟨f,g,fun a x => congrFun (h a) x⟩⟩,
    fun ⟨r⟩ => ⟨r.ev,r.ab,fun a => funext (r.ev_ab a)⟩⟩

/-- R44. The mapping complex is the full internal hom. -/
theorem diagonal (X : SSet.{u}) [hx : KanComplex X] :
    (∃ e : X ⟶ (ihom X).obj X, Function.Surjective (mapπ₀ e)) ↔
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (SSet.const x)) := by
  exact NaturalCoherence.HomotopyDiagonal.exists_surjective_iff_simpliciallyContractible

theorem components {X : SSet.{u}} (h : Ordered X)
    (p : SSet.toTop.obj (core X : SSet.{u})) : ContractibleSpace (pathComponent p) := by
  let : X.Quasicategory := h.1
  exact NaturalCoherence.CoreComponents.core_pathComponent_contractibleSpace (X := X) h.2 p

/-- R41. Applies separately to every stage and to the limit when it satisfies Ordered. -/
theorem positive {X : SSet.{u}} (h : Ordered X)
    (p : SSet.toTop.obj (core X : SSet.{u})) (m : ℕ) (hm : 0 < m) :
    Subsingleton (HomotopyGroup (Fin m) (SSet.toTop.obj (core X : SSet.{u})) p) := by
  exact NaturalCoherence.CHPOBridge.IsHPO.positive_groups (X := X) h p m hm

theorem boundarySphere (n : ℕ) :
    Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1) ≃ₜ
      SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) := by
  exact ⟨TopCat.homeoOfIso (NaturalCoherence.Pointed.boundarySphere n)⟩

theorem noBoundarySummand {X : SSet.{0}} (h : Ordered X) (n : ℕ) :
    IsEmpty ((core X : SSet.{0}) ≅
      (TopCat.toSSet.obj (SSet.toTop.obj (∂Δ[n+2] : SSet.{0})) ⨿ Δ[0])) := by
  exact NaturalCoherence.Pointed.boundaryUnconditional X h n

/-- R01–03, R05. Free extension, strict representability and obstruction on the original input. -/
theorem chosen (A : SSet.{0}) :
    ∃ (F : Choice.{0}) (j : A ⟶ F.X), Universal A F j ∧ Represents A F j ∧ Parametric F j ∧ Criterion F.X ∧
      (∀ n (b : (∂Δ[n] : SSet.{0}) ⟶ F.X), KanComplex (Fiber b) ∧
        (WeakPoint A → (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from (Fiber b)))) ∧
      ((∀ n, AllExtend F.X n) ↔ WeakPoint A) ∧
      (AllExtend F.X 1 ↔ Subsingleton (π₀ A)) ∧
      ∀ n, AllExtend F.X (n+2) ↔
        ∀ x : SSet.toTop.obj A, Subsingleton (π_ (n+1) (SSet.toTop.obj A) x) := by
  let pack (K : NaturalCoherence.ChosenKan.{0}) : Choice.{0} := ⟨K.X,K.fill,K.fill_spec⟩
  let unpack (K : Choice.{0}) : NaturalCoherence.ChosenKan.{0} := ⟨K.X,K.fill,K.spec⟩
  let F := NaturalCoherence.free A
  let j := NaturalCoherence.unit A
  have univ : Universal A (pack F) j := by
    refine ⟨inferInstance, NaturalCoherence.unit_anodyne A, ?_⟩
    intro K x
    let l := NaturalCoherence.lift (unpack K) x
    refine ⟨l.hom, ⟨l.strict,NaturalCoherence.unit_lift _ _⟩, ?_⟩
    rintro f ⟨s,e⟩
    exact congrArg (fun g : F ⟶ unpack K => g.hom)
      (NaturalCoherence.lift_unique (unpack K) x ⟨f,s⟩ e)
  have rep : Represents A (pack F) j := by
    intro S
    constructor
    · intro a b e
      have eq : a.act = b.act := by
        funext K x
        obtain ⟨f,⟨s,rfl⟩,_⟩ := univ.2.2 K x
        rw [a.nat _ _ f s, b.nat _ _ f s]
        exact congrArg (· ≫ f) e
      cases a; cases b; congr
    · intro g
      let w := (NaturalCoherence.NatOp.equiv A S).symm g
      exact ⟨⟨fun K x => w.op (unpack K) x, fun K L f s x =>
        w.nat (unpack K) (unpack L) ⟨f,s⟩ x⟩, (NaturalCoherence.NatOp.equiv A S).apply_symm_apply g⟩
  refine ⟨pack F,j,univ,rep,?_,?_,fun _ b => ⟨NaturalCoherence.fiber_kanComplex (A := A) b,
    fun h => NaturalCoherence.fiber_isContractibleKan (A := A) h b⟩,?_,?_,?_⟩
  · intro n b
    let E (m : ℕ) := NaturalCoherence.fiberHomEquiv (A := A) b m
    let make (m : ℕ) (g : Δ[m] ⟶ Fiber b) : Family (pack F) j b m :=
      ⟨⟨fun K x => (E m g).val ≫ (NaturalCoherence.lift (unpack K) x).hom, by
        intro K L f hf x
        have h := NaturalCoherence.lift_comp_strict x (show unpack K ⟶ unpack L from ⟨f,hf⟩)
        exact (congrArg (fun z : F ⟶ unpack L => (E m g).val ≫ z.hom) h.symm).trans
          (Category.assoc _ _ _).symm⟩, by
        intro K f hf
        change _ ≫ (E m g).val ≫ (NaturalCoherence.lift (unpack K) (j ≫ f)).hom = _
        rw [← NaturalCoherence.lift_unique (unpack K) (j ≫ f) ⟨f,hf⟩ rfl,
          ← Category.assoc, (E m g).property, Category.assoc]⟩
    have eval (m : ℕ) (g : Δ[m] ⟶ Fiber b) : (make m g).val.act (pack F) j = (E m g).val := by
      change _ ≫ (NaturalCoherence.lift F (NaturalCoherence.unit A)).hom = _
      rw [NaturalCoherence.lift_self]
      exact Category.comp_id _
    have bij (m : ℕ) : Function.Bijective (make m) := by
      constructor
      · intro a b' eq
        apply (E m).injective
        exact Subtype.ext (by rw [← eval,← eval,eq])
      · intro w
        have eq := w.property (pack F) (𝟙 _) (by unfold Strict; intros; simp)
        simp only [Category.comp_id] at eq
        let z : NaturalCoherence.FiberSimplex (A := A) b m := ⟨w.val.act (pack F) j,eq⟩
        refine ⟨(E m).symm z,Subtype.ext ?_⟩
        apply (rep _).injective
        exact (eval _ _).trans (congrArg Subtype.val ((E m).apply_symm_apply z))
    refine ⟨fun m => Equiv.ofBijective _ (bij m),eval,?_⟩
    intro m k θ g K x
    change (E k (θ ≫ g)).val ≫ _ = _ ≫ (E m g).val ≫ _
    have he := NaturalCoherence.fiberHomEquiv_comp (A := A) b θ g
    exact (congrArg (fun z => z.val ≫ (NaturalCoherence.lift (unpack K) x).hom) he).trans
      (Category.assoc _ _ _)
  · exact ⟨fun b => (NaturalCoherence.exists_naturalFiller_iff (A := A) b).symm.trans
      (NaturalCoherence.exists_naturalFiller_one_iff (A := A) b),
      fun _ b => (NaturalCoherence.exists_naturalFiller_iff (A := A) b).symm.trans
        (NaturalCoherence.RealObstruction.filler_iff_null (A := A) b)⟩
  · exact (forall_congr' fun n => (NaturalCoherence.forall_exists_naturalFiller_iff_extends
      (A := A) (n := n)).symm).trans NaturalCoherence.forall_exists_naturalFiller_iff
  · exact (NaturalCoherence.forall_exists_naturalFiller_iff_extends (A := A) (n := 1)).symm.trans
      NaturalCoherence.forall_exists_naturalFiller_one_iff_input
  · intro n
    exact (NaturalCoherence.forall_exists_naturalFiller_iff_extends (A := A) (n := n+2)).symm.trans
      (NaturalCoherence.Stick.obstruction A n)

/-- R44. A homotopy right inverse suffices. -/
theorem retract (X : SSet.{u}) [hx : KanComplex X] :
    (∃ (e : X ⟶ (ihom X).obj X) (a : (ihom X).obj X ⟶ X),
      Nonempty (SSet.Homotopy (a ≫ e) (𝟙 _))) ↔
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (SSet.const x)) := by
  refine Iff.trans ?_ (NaturalCoherence.HomotopyDiagonal.nonempty_homotopyFullRetract_iff (X := X))
  exact ⟨fun ⟨e,a,⟨h⟩⟩ => ⟨⟨e,a,h⟩⟩,fun ⟨r⟩ => ⟨r.ev,r.ab,⟨r.htpy⟩⟩⟩

/-- R40. The comparison triangle is oriented with source degeneracy. -/
theorem comparisons {X : SSet.{u}} (h : Ordered X) :
    KanComplex (core X : SSet.{u}) ∧
    ∀ (x y : (core X : SSet.{u}) _⦋0⦌),
      let W := LMap (core X : SSet.{u}) x y
      ∀ p q : W _⦋0⦌, (∃ a : W _⦋1⦌, W.δ 1 a = p ∧ W.δ 0 a = q) ∧
        ∀ a b : W _⦋1⦌, W.δ 1 a = p → W.δ 0 a = q → W.δ 1 b = p → W.δ 0 b = q →
        ∃ t : W _⦋2⦌, W.δ 0 t = b ∧ W.δ 1 t = a ∧ W.δ 2 t = W.σ 0 p := by
  let : X.Quasicategory := h.1
  refine ⟨NaturalCoherence.JoyalCore.kanComplex_core X,?_⟩
  intro x y W p q
  have m := NaturalCoherence.QuasiCore.core_emptyOrContractibleMaps (X := X) h.2 x y
  have r := NaturalCoherence.QuasiCore.comparison_unique
    (NaturalCoherence.QuasiCore.allSpheresFill_iff.mpr (m.resolve_left (fun he => he.false p))) p q
  obtain ⟨a⟩ := r.1
  exact ⟨⟨a.simplex,a.face1,a.face0⟩,fun b c u v w z => r.2 ⟨b,u,v⟩ ⟨c,w,z⟩⟩

/-- R42. Every map from a Kan complex to a poset nerve factors through the discrete subobject. -/
theorem poset (P : Type u) [hp : PartialOrder P] :
    let D : SSet.{u} := (Functor.const _).obj P
    KanComplex D ∧ ∃ i : D ⟶ nerve P, (∀ m (p : P), i.app m p = ((Functor.const (Fin (m.unop.len+1))).obj p : (nerve P).obj m)) ∧
      (∀ m, Function.Injective (i.app m)) ∧
      ∀ (K : SSet.{u}) [hk : KanComplex K] (g : K ⟶ nerve P), ∃ f : K ⟶ D, f ≫ i = g := by
  obtain ⟨h,e,f⟩ := NaturalCoherence.PosetCore.maximal_kan_core P
  exact ⟨h,NaturalCoherence.PosetCore.discToNerve P,fun _ _ => rfl,e,f⟩

/-- R11 and R13 input shapes. -/
theorem shapes : WeakPoint Mixed ∧ WeakPoint Spine := by
  exact ⟨NaturalCoherence.Shape.Mixed.weaklyContractible,NaturalCoherence.Shape.Spine.weaklyContractible⟩

/-- R06. The three specified edges do not bound. Every tetrahedral boundary does. -/
theorem circleExample :
    ∃ (F : Choice.{0}) (j : Circle ⟶ F.X), Universal Circle F j ∧
      AllExtend F.X 3 ∧ ∃ b : (∂Δ[2] : SSet.{0}) ⟶ F.X,
        let e := point (Δ[1] : SSet.{0}) ≫ (pushout.inr _ _ : Δ[0] ⟶ Circle) ≫ j
        (∀ i : Fin 3, SSet.boundary.ι i ≫ b =
          ![e,e,(pushout.inl _ _ : Δ[1] ⟶ Circle) ≫ j] i) ∧
        ¬ ∃ g : Δ[2] ⟶ F.X, ∂Δ[2].ι ≫ g = b := by
  let F := NaturalCoherence.free NaturalCoherence.circle.{0}
  refine ⟨⟨F.X,F.fill,F.fill_spec⟩,NaturalCoherence.unit _,?_,?_,NaturalCoherence.circleBoundary,
    ?_,?_⟩
  · refine ⟨NaturalCoherence.mono_unit Circle,NaturalCoherence.unit_anodyne _,?_⟩
    intro K x
    let L : NaturalCoherence.ChosenKan.{0} := ⟨K.X,K.fill,K.spec⟩
    let l := NaturalCoherence.lift L x
    refine ⟨l.hom,⟨l.strict,NaturalCoherence.unit_lift L x⟩,?_⟩
    rintro f ⟨s,e⟩
    exact congrArg (fun g : F ⟶ L => g.hom) (NaturalCoherence.lift_unique L x ⟨f,s⟩ e)
  · exact NaturalCoherence.forall_exists_naturalFiller_iff_extends.mp
      NaturalCoherence.forall_exists_naturalFiller_circle_three
  · exact fun i => NaturalCoherence.boundary.IsCompatible.ι_desc NaturalCoherence.isCompatible_circleFaces i
  · exact fun e => NaturalCoherence.not_exists_naturalFiller_circleBoundary
      ((NaturalCoherence.exists_naturalFiller_iff NaturalCoherence.circleBoundary).mpr e)

theorem decorated :
    (∀ K : Choice.{0}, ∃ D : DecoratedFill K.X, ∀ {n} {i : Fin (n+2)}
      (h : (Λ[n+1,i] : SSet.{0}) ⟶ K.X) e, D.fill h e = K.fill h) ∧
    (∀ A : SSet.{0}, ∃ X j D, FreeExtras A X j D) ∧
    ∃ (A X : SSet.{0}) (j : A ⟶ X) (D : DecoratedFill X), FreeExtras A X j D ∧
      ∃ (h : (Λ[1,0] : SSet.{0}) ⟶ X) (e e' : ℕ → X _⦋0⦌), D.fill h e ≠ D.fill h e' := by
  let pack (A : SSet.{0}) : DecoratedFill (NaturalCoherence.DecoratedFree.obj A) :=
    ⟨(NaturalCoherence.DecoratedFree.freeFill A).fill,(NaturalCoherence.DecoratedFree.freeFill A).fill_spec⟩
  have hf (A : SSet.{0}) : FreeExtras A _ (NaturalCoherence.DecoratedFree.unit A) (pack A) := by
    refine ⟨NaturalCoherence.DecoratedFree.mono_unit A,NaturalCoherence.DecoratedFree.anodyne_unit A,
      NaturalCoherence.DecoratedFree.kanComplex_obj A,?_⟩
    intro K E x
    let L : NaturalCoherence.NativeDecorated.DecoratedFill K := ⟨E.fill,E.fill_spec⟩
    exact ⟨NaturalCoherence.DecoratedFree.lift A L x,
      ⟨NaturalCoherence.DecoratedFree.lift_strict A L x,NaturalCoherence.DecoratedFree.unit_lift A L x⟩,
      fun f h => NaturalCoherence.DecoratedFree.lift_unique A L x f h.1 h.2⟩
  obtain ⟨A,h,e,e',hne⟩ := NaturalCoherence.DecoratedFree.free_fill_depends_on_extra
  exact ⟨fun K => ⟨⟨fun h _ => K.fill h,fun h _ => K.spec h⟩,fun _ _ => rfl⟩,
    fun B => ⟨_,_,_,hf B⟩,A,_,_,_,hf A,h,e,e',hne⟩

/-- R36. Closed normal forms remain distinct under the full conversion relation. -/
theorem separation :
    I.isClosed ∧ K.isClosed ∧ (∀ N, ¬ BetaEtaStep I N) ∧
      (∀ N, ¬ BetaEtaStep K N) ∧ ¬ BetaEtaConv I K := by
  exact ⟨rfl,rfl,NaturalCoherence.Lambda.normal_I,NaturalCoherence.Lambda.appFree_normal trivial,NaturalCoherence.Lambda.I_not_conv_K⟩

/-- R45. The surjection q presents exactly the open-term quotient. An interpretation
class is described by its equality predicates, indexed by all of its models. -/
theorem lambdaCarrier :
    ∃ (ren : (ℕ → ℕ) → Term → Term) (sub : (ℕ → Term) → Term → Term)
      (extend : Term → (ℕ → Term) → ℕ → Term),
      (∀ f n, ren f (var n) = var (f n)) ∧
      (∀ f M N, ren f (app M N) = app (ren f M) (ren f N)) ∧
      (∀ (f g : ℕ → ℕ), g 0 = 0 → (∀ i, g (i+1) = f i + 1) → ∀ M, ren f (lam M) = lam (ren g M)) ∧
      (∀ x σ, extend x σ 0 = x ∧ ∀ i, extend x σ (i+1) = σ i) ∧
      (∀ σ n, sub σ (var n) = σ n) ∧
      (∀ σ M N, sub σ (app M N) = app (sub σ M) (sub σ N)) ∧
      (∀ σ M, sub σ (lam M) = lam (sub (extend (var 0) (ren Nat.succ ∘ σ)) M)) ∧
    ∃ (D : Type) (q : Term → D) (ev : D → D → D) (den : Term → (ℕ → D) → D),
      Function.Surjective q ∧ (∀ M N, q M = q N ↔ BetaEtaConv M N) ∧
      (∀ M N, ev (q M) (q N) = q (app M N)) ∧ Function.Injective ev ∧
      (¬ Function.Surjective ev) ∧
      (∀ M (σ : ℕ → Term), den M (q ∘ σ) = q (sub σ M)) ∧
      (∀ M ρ (τ : ℕ → D), (∀ i, τ (i+1) = ρ i) → ev (den (lam M) ρ) (τ 0) = den M τ) ∧
      ∀ (ι : Type) (E : ι → Term → Term → Prop),
        (∀ i M N, BetaEtaConv M N → E i M N) →
        (∃ i, ∀ M N, E i M N ↔ ∀ ρ, den M ρ = den N ρ) →
        ∀ M N, (∀ i, E i M N) ↔ BetaEtaConv M N := by
  refine ⟨NaturalCoherence.Lambda.rename,NaturalCoherence.Lambda.inst,NaturalCoherence.Lambda.cons,fun _ _ => rfl,fun _ _ _ => rfl,?_,
    fun _ _ => ⟨rfl,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro f g h e M
    have E : g = NaturalCoherence.Lambda.liftR f := funext fun i => by
      cases i with
      | zero => exact h
      | succ i => exact e i
    subst g; rfl
  · intro σ M
    have E : NaturalCoherence.Lambda.cons (var 0) (NaturalCoherence.Lambda.rename Nat.succ ∘ σ) =
        NaturalCoherence.Lambda.up σ := funext fun i => by cases i <;> rfl
    rw [E]; rfl
  refine ⟨TM,cls,termModel.ev,termModel.den,fun a => ⟨a.out,cls_out a⟩,
    fun _ _ => cls_eq_iff,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · exact fun a b h => imageEquiv.injective (Subtype.ext h)
  · exact fun h => termModel_not_forall_adm (fun f => (image_exact f).mpr (h f))
  · intro M σ
    rw [termModel_den, cls_eq_iff]
    exact conv_inst_right M (fun n => out_cls (σ n))
  · intro M ρ τ ht
    have e : scons (τ 0) ρ = τ := funext fun i => by
      cases i with
      | zero => rfl
      | succ i => exact (ht i).symm
    exact (termModel.ev_ab _ (termModel.adm_den M ρ) (τ 0)).trans (congrArg (termModel.den M) e)
  · rintro ι E hs ⟨i,hi⟩ M N
    exact ⟨fun h => (termModel_complete M N).mp ((hi M N).mp (h i) generic),
      fun h j => hs j M N h⟩

/-- R14–15. The map is induced by the realization unit, with both endpoints fixed. -/
theorem endpoints {X : SSet.{0}} [hx : KanComplex X] (a b : X _⦋0⦌) :
    let f := onLeft (sSetTopAdj.unit.app X) (a := a) (b := b) rfl rfl
    ∃ g, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 _)) := by
  exact NaturalCoherence.Endpoint.comparison a b

theorem singularPaths {T : TopCat.{0}} (x y : T) :
    Nonempty (LMap (TopCat.toSSet.obj T) (pt x) (pt y) ≅
      TopCat.toSSet.obj (TopCat.of (_root_.Path x y))) := by
  exact ⟨NaturalCoherence.Endpoint.pathIso x y⟩

/-- R32. The comparison is multiplicative and induced by evaluation, on representatives. -/
theorem singularGroups {T : TopCat.{0}} (x : T) :
    let B := fixedVertices (pt x)
    let K := B.toSSet
    let R := SSet.toTop.obj K
    let ev : R ⟶ T := (sSetTopAdj.homEquiv _ _).symm B.ι
    KanComplex K ∧ ∃ a : K _⦋0⦌, a.val = pt x ∧
      Nonempty (LMap K a a ≅ TopCat.toSSet.obj (TopCat.of (_root_.Path x x))) ∧
      let v := TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ a)
      ∃ e : ev v = x, ∀ n, ∃ φ : π_ (n+1) R v ≃* π_ (n+1) T x,
        ∀ p : Ω^ (Fin (n+1)) R v, φ ⟦p⟧ =
          ⟦(⟨ev.hom.comp p.val,fun t ht => (congrArg ev (p.property t ht)).trans e⟩ :
            Ω^ (Fin (n+1)) T x)⟧ := by
  exact ⟨(inferInstance : KanComplex (NaturalCoherence.Stick.K x)),NaturalCoherence.Stick.a x,
    rfl,⟨NaturalCoherence.Endpoint.basedPath x⟩,NaturalCoherence.Stick.eval_vertex x,
    fun n => ⟨NaturalCoherence.Stick.realization x n,fun p => NaturalCoherence.Stick.canonical
      (x := x) (n := n) ⟦p⟧⟩⟩

/-- R43. Both terminal evaluations in the presheaf formula. -/
theorem presheaf (S : SSet.{u}) :
    Nonempty ((core ((ihom (Δ[0] : SSet.{u})).obj
      ((ihom (Δ[0] : SSet.{u}).op).obj S)) : SSet.{u}) ≅ (core S : SSet.{u})) := by
  exact ⟨NaturalCoherence.PresheafEvaluation.atPoint S⟩

/-- R41. Even an injection of the underlying sets of top groups is impossible. -/
theorem noSurvival {X : SSet.{0}} (h : Ordered X) (n : ℕ)
    (p : SSet.toTop.obj (core X : SSet.{0})) :
    ∃ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1,
      ¬ ∃ f : π_ (n+1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1) s →
        π_ (n+1) (SSet.toTop.obj (core X : SSet.{0})) p, Function.Injective f := by
  exact ⟨_, NaturalCoherence.Pointed.noSurvival (X := X) h n p⟩

section
open CategoryTheory.Bicategory
universe v w
variable {B : Type u} [bic : Bicategory.{w,v} B] {a b c d : B}
variable {x X : a ⟶ b} {y Y : b ⟶ c} {z Z : c ⟶ d}
  {p P : a ⟶ c} {q Q : b ⟶ d} {r R : a ⟶ d}
theorem faceDefect_equation
    (i : x ≅ X) (j : y ≅ Y) (k : z ≅ Z) (l : p ≅ P) (m : q ≅ Q) (n : r ≅ R)
    (s : p ≅ x ≫ y) (t : q ≅ y ≫ z) (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (A : X ≫ Y ⟶ P) (D : Y ≫ Z ⟶ Q) (C : P ≫ Z ⟶ R) (E : X ≫ Q ⟶ R)
    (schedule : s.inv ▷ z ≫ u.inv = (α_ x y z).hom ≫ x ◁ t.inv ≫ v.inv)
    (tet : A ▷ Z ≫ C = (α_ X Y Z).hom ≫ X ◁ D ≫ E) :
    hatLeft u (faceDefect s i j l A) ≫ faceDefect u l k n C =
    hatRight v (faceDefect t j k m D) ≫ faceDefect v i m n E := by
  exact NaturalCoherence.AppendixA.faceDefect_equation i j k l m n s t u v A D C E schedule tet
theorem defect_propagation (u : r ≅ p ≫ z) (v : r ≅ x ≫ q)
    (hz : Function.Injective (fun f : p ⟶ p => f ▷ z))
    (hx : Function.Injective (fun f : q ⟶ q => x ◁ f))
    (A : p ⟶ p) (D : q ⟶ q) (C E : r ⟶ r)
    (h : hatLeft u A ≫ C = hatRight v D ≫ E) :
    (D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → A = 𝟙 _) ∧
    (A = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _ → D = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → E = 𝟙 _ → C = 𝟙 _) ∧
    (A = 𝟙 _ → D = 𝟙 _ → C = 𝟙 _ → E = 𝟙 _) := by
  exact NaturalCoherence.AppendixA.defect_propagation u v hz hx A D C E h
end

end Paper
end
