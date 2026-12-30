import TriangulatedModel.SmallPieces

/-!
# Testing injective fibrations on small pairs

Factor p as i followed by q, with i an injective trivial cofibration and
q an injective fibration. Partial retractions are required to lie over
the base. A maximal one is everywhere defined by the small overlap tests.
-/
open CategoryTheory Limits MonoidalCategory Opposite
open SSet TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

namespace SmallTest
variable {X Z Y : Cubes.{u}} {i : X ⟶ Z} {p : X ⟶ Y} {q : Z ⟶ Y} {R : Motion i}

private abbrev Relation (_i : X ⟶ Z) :=
  ∀ j d, (Z.obj j).obj d → (X.obj j).obj d → Prop

private structure Partial (R : Motion i) (p : X ⟶ Y) (q : Z ⟶ Y) (g : Relation i) : Prop where
  extendsId (j d x) : g j d ((i.app j).app d x) x
  over {j d z x} : g j d z x → (p.app j).app d x = (q.app j).app d z
  unique {j d z x y} : g j d z x → g j d z y → x = y
  face {j d e} (f : d ⟶ e) {z x} : g j d z x →
    g j e ((Z.obj j).map f z) ((X.obj j).map f x)
  next {j k} (f : j ⟶ k) {d z x} : g j d z x →
    g k d ((Z.map f).app d z) ((X.map f).app d x)
  closed {j d z x} (t : (Δ[1] : SSet.{u}).obj d) :
    g j d z x → ∃ y, g j d ((R.H j).app d (z,t)) y

private theorem maximum (R : Motion i) (w : i ≫ q = p) :
    ∃ g, Maximal (Partial R p q) g := by
  let b : Relation i := fun j d z x => z = (i.app j).app d x
  have b₀ : Partial R p q b := by
    constructor
    · exact fun _ _ _ => rfl
    · rintro j d _ x rfl
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app w j) d) x).symm
    · intro j d z x y hx hy
      have e (t) : (R.r j).app d ((i.app j).app d t) = t :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (R.left j) d) t
      exact (e x).symm.trans ((congrArg ((R.r j).app d) (Eq.trans (Eq.symm hx) hy)).trans (e y))
    · rintro j d e f _ x rfl
      exact (ConcreteCategory.congr_hom ((i.app j).naturality f) x).symm
    · rintro j k f d _ x rfl
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) d) x).symm
    · rintro j d _ x t rfl
      exact ⟨x,ConcreteCategory.congr_hom (NatTrans.congr_app (R.fixed j) d) ⟨x,t⟩⟩
  suffices ∃ g, b ≤ g ∧ Maximal (Partial R p q) g from ⟨_,this.choose_spec.2⟩
  apply zorn_le_nonempty₀ {g | Partial R p q g} _ b b₀
  intro c hc chain a ha
  have good {g} (h : g ∈ c) : Partial R p q g := hc h
  refine ⟨fun j d z x => ∃ g ∈ c, g j d z x,?_,fun g h j d z x hg => ⟨g,h,hg⟩⟩
  constructor
  · exact fun j d x => ⟨a,ha,(good ha).extendsId j d x⟩
  · rintro j d z x ⟨_,h,t⟩
    exact (good h).over t
  · rintro j d z x y ⟨_,h,t⟩ ⟨_,k,u⟩
    rcases chain.total h k with e|e
    · exact (good k).unique (e j d z x t) u
    · exact (good h).unique t (e j d z y u)
  · rintro j d e f z x ⟨g,h,t⟩
    exact ⟨g,h,(good h).face f t⟩
  · rintro j k f d z x ⟨g,h,t⟩
    exact ⟨g,h,(good h).next f t⟩
  · rintro j d z x t ⟨g,h,hx⟩
    obtain ⟨y,hy⟩ := (good h).closed t hx
    exact ⟨y,g,h,hy⟩

variable {g : Relation i}

private def Partial.dom (h : Partial R p q g) : Piece R where
  part j :=
    { obj d := {z | ∃ x, g j d z x}
      map f := fun _ ⟨_,hx⟩ => ⟨_,h.face f hx⟩ }
  next f := fun {_ _} ⟨_,hx⟩ => ⟨_,h.next f hx⟩
  path t := fun ⟨_,hx⟩ => h.closed t hx

private def Partial.read (h : Partial R p q g) :
    h.dom.diagram ⟶ X where
  app j :=
    { app d := ↾fun z => (show ∃ x, g j d z.val x from z.2).choose
      naturality d e f := by
        apply ConcreteCategory.hom_ext; intro z
        exact h.unique (show ∃ x, g j e ((Z.obj j).map f z.val) x from h.dom.part j |>.map f z.2).choose_spec
          (h.face f (show ∃ x, g j d z.val x from z.2).choose_spec) }
  naturality j k f := by
    apply SSet.hom_ext; intro d
    apply ConcreteCategory.hom_ext; intro z
    exact h.unique (show ∃ x, g k d ((Z.map f).app d z.val) x from h.dom.next f z.2).choose_spec
      (h.next f (show ∃ x, g j d z.val x from z.2).choose_spec)

private def Piece.other (P Q : Piece R) : (P.overlap Q).diagram ⟶ Q.diagram where
  app j := Subcomplex.homOfLE (show (P.overlap Q).part j ≤ Q.part j from inf_le_right)
  naturality _ _ _ := rfl

private theorem Partial.reads (h : Partial R p q g) (j d) (z : (h.dom.diagram.obj j).obj d) :
    g j d z.val ((h.read.app j).app d z) :=
  (show ∃ x, g j d z.val x from z.2).choose_spec

private theorem Partial.extend (h : Partial R p q g) (P : Piece R)
    (a : P.diagram ⟶ X) (ha : P.inclusion h.dom ≫ a = P.other h.dom ≫ h.read)
    (ka : a ≫ p = P.forget ≫ q) :
    ∃ g' : Relation i, Partial R p q g' ∧ g ≤ g' ∧
      ∀ j d (z : (P.diagram.obj j).obj d), g' j d z.val ((a.app j).app d z) := by
  have agree {j d} {z : (Z.obj j).obj d} {x} (t : g j d z x) (e : z ∈ (P.part j).obj d) :
      (a.app j).app d ⟨z,e⟩ = x := by
    let y : ((P.overlap h.dom).diagram.obj j).obj d := ⟨z,e,⟨x,t⟩⟩
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ha j) d) y
    exact eq.trans (h.unique (h.reads j d (((P.other h.dom).app j).app d y)) t)
  let g' : Relation i := fun j d z x =>
    g j d z x ∨ ∃ e : z ∈ (P.part j).obj d, x = (a.app j).app d ⟨z,e⟩
  refine ⟨g',?_,fun _ _ _ _ t => .inl t,fun _ _ z => .inr ⟨z.2,rfl⟩⟩
  constructor
  · exact fun j d x => .inl (h.extendsId j d x)
  · rintro j d z x (t | ⟨e,rfl⟩)
    · exact h.over t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ka j) d) ⟨z,e⟩
  · rintro j d z x y (t | ⟨e,rfl⟩) (u | ⟨f,rfl⟩)
    · exact h.unique t u
    · exact (agree t f).symm
    · exact agree u e
    · rfl
  · rintro j d b f z x (t | ⟨e,rfl⟩)
    · exact .inl (h.face f t)
    · exact .inr ⟨(P.part j).map f e,
        (ConcreteCategory.congr_hom ((a.app j).naturality f) ⟨z,e⟩).symm⟩
  · rintro j k f d z x (t | ⟨e,rfl⟩)
    · exact .inl (h.next f t)
    · exact .inr ⟨P.next f e,
        (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) d) ⟨z,e⟩).symm⟩
  · rintro j d z x u (t | ⟨e,rfl⟩)
    · obtain ⟨y,hy⟩ := h.closed u t
      exact ⟨y,.inl hy⟩
    · exact ⟨_,.inr ⟨P.path u e,rfl⟩⟩

private theorem total (hp : Tests.{u,v} p) (max : Maximal (Partial R p q) g)
    (j d) (z : (Z.obj j).obj d) : ∃ x, g j d z x := by
  let P := generated R z
  have h := max.prop
  have t := P.trivial h.dom (fun k b x => ⟨x,h.extendsId k b x⟩)
  have hs : ∀ k b, Small.{v} ((P.diagram.obj k).obj b) := generated_small R z
  have sq : CommSq (P.other h.dom ≫ h.read) (P.inclusion h.dom) p (P.forget ≫ q) := by
    constructor
    apply NatTrans.ext; funext k
    apply SSet.hom_ext; intro b
    apply ConcreteCategory.hom_ext; intro x
    exact h.over (h.reads k b (((P.other h.dom).app k).app b x))
  have := (hp _ (P.smallOverlap h.dom hs) hs t).sq_hasLift sq
  obtain ⟨g',hg',e,a⟩ := h.extend P sq.lift sq.fac_left sq.fac_right
  let y : (P.diagram.obj j).obj d := ⟨z,⟨.seed,rfl⟩⟩
  exact ⟨_,max.le_of_ge hg' e j d z _ (a j d y)⟩

theorem retraction (hp : Tests.{u,v} p) (hi : trivialCofibrations Cubes i)
    (hq : fibrations Cubes q) (w : i ≫ q = p) : ∃ r : Z ⟶ X, i ≫ r = 𝟙 X ∧ r ≫ p = q := by
  obtain ⟨g,hg⟩ := maximum (motion p q hi hp hq w) w
  have h := hg.prop
  let cover : Z ⟶ h.dom.diagram :=
    { app j :=
        { app d := ↾fun z => ⟨z,total hp hg j d z⟩
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  refine ⟨cover ≫ h.read,?_,?_⟩
  · apply NatTrans.ext; funext j
    apply SSet.hom_ext; intro d
    apply ConcreteCategory.hom_ext; intro x
    exact h.unique (h.reads j d ((cover.app j).app d ((i.app j).app d x))) (h.extendsId j d x)
  · apply NatTrans.ext; funext j
    apply SSet.hom_ext; intro d
    apply ConcreteCategory.hom_ext; intro z
    exact h.over (h.reads j d ((cover.app j).app d z))

end SmallTest

/-- Injective fibrations are detected on trivial cofibrations with both
diagrams pointwise small. The test universe v can be zero for every u. -/
theorem fibration_of_small_tests {X Y : Cubes.{u}} (p : X ⟶ Y)
    (h : SmallTest.Tests.{u,v} p) : Fibration p := by
  let F := MorphismProperty.factorizationData (trivialCofibrations Cubes) (fibrations Cubes) p
  obtain ⟨r,e,d⟩ := SmallTest.retraction h F.hi F.hp F.fac
  have t : RetractArrow p F.p :=
    { i := Arrow.homMk F.i (𝟙 Y) (F.fac.trans (Category.comp_id p).symm)
      r := Arrow.homMk r (𝟙 Y) (d.trans (Category.comp_id F.p).symm)
      retract := by ext <;> simp [e] }
  exact (fibration_iff _).mpr (MorphismProperty.of_retract t F.hp)

theorem fibration_iff_small_tests {X Y : Cubes.{u}} (p : X ⟶ Y) :
    Fibration p ↔ SmallTest.Tests.{u,v} p :=
  ⟨fun _h _ _ _ _ _ t => MorphismProperty.hasLiftingProperty_of_wfs _ _ t (mem_fibrations _),
    fibration_of_small_tests p⟩

end RSTT.Triangulated
