import OperadGeometry.Marking
import FinLifts.Mapping

/-!
# Fixed-base operation spaces and the arity decomposition

Work directly with the Kan complexes of the enriched presentation.
The projection maps are genuine whiskering maps on the strict fibers.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits
variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y Z : ListObj q A} {n : ℕ}

abbrev Ops (B : Type) (X Y : ListObj q A) (f : Based X.arity Y.arity) :=
  Track (Projections.Ops X Y f) (Labels B Y.arity)

abbrev operations (B : Type) [AddCommGroup B] (X Y : ListObj q A)
    (f : Based X.arity Y.arity) := nerve (Ops B X Y f)

theorem operations_kan (B : Type) [AddCommGroup B] (X Y : ListObj q A)
    (f : Based X.arity Y.arity) : (operations B X Y f).KanComplex :=
  ClassifyingDiagram.Higher.kan _

theorem operations_loop [Nontrivial B] {f : Based X.arity Y.arity}
    (u : Projections.Ops X Y f) (j : Fin Y.arity) :
    ClassifyingDiagram.Higher.hasLoop (operations B X Y f) := by
  obtain ⟨b,hb⟩ := exists_ne (0 : B)
  exact Track.loop u (fun _ => b) (fun h => hb (congrFun h j))

def incl (B : Type) [AddCommGroup B] (X Y : ListObj q A)
    (f : Based X.arity Y.arity) : operations B X Y f ⟶ space B X Y :=
  nerveMap (Track.along Subtype.val (AddMonoidHom.id _))

def record {f : Based X.arity Y.arity} (u : ComposableArrows (Hom B X Y) n)
    (h : (u.obj 0).val.base = f) : ComposableArrows (Ops B X Y f) n where
  obj i := ⟨⟨(u.obj i).val, (congrArg Op.base (at_zero u i)).symm.trans h⟩⟩
  map g := ⟨(u.map g).label, Subtype.ext (u.map g).same⟩
  map_id i := Track.Cell.ext (by change (u.map (𝟙 i)).label = 0; rw [u.map_id]; rfl)
  map_comp a b := Track.Cell.ext (by
    change (u.map (a ≫ b)).label = (u.map a).label + (u.map b).label
    rw [u.map_comp, Track.comp_label])

/-- This is the strict fiber of the enriched projection over the specified
pointed map. As the projection is a Kan fibration it computes a homotopy fiber. -/
theorem fiber (B : Type) [AddCommGroup B] (X Y : ListObj q A)
    (f : Based X.arity Y.arity) :
    IsPullback (incl B X Y f) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((projection q A B).map (tag B Y) (tag B X))
      (SSet.const (X := Δ[0]) (Y := discrete (op (size Y) ⟶ op (size X)))
        (show size X ⟶ size Y from f).op) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro t
    exact congrArg (fun a : size X ⟶ size Y => a.op) ((t.obj 0).val.property)
  · rintro v w ⟨h,_⟩
    change ComposableArrows (Ops B X Y f) d.unop.len at v w
    refine Track.ext_chain (fun i => Subtype.ext ?_) ?_
    · exact congrArg (fun t : ComposableArrows (Hom B X Y) d.unop.len => (t.obj i).val) h
    · intro i j a
      exact congrArg (fun t : ComposableArrows (Hom B X Y) d.unop.len => (t.map a).label) h
  · intro u z e
    have he := congrArg (fun a : op (size Y) ⟶ op (size X) => a.unop) e
    refine ⟨record (B := B) (X := X) (Y := Y) (n := d.unop.len) (f := f) u he, ?_, ?_⟩
    · exact Track.ext_chain (fun _ => rfl) (fun _ => rfl)
    · apply SSet.stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _

abbrev πmap {m : ℕ} (i : Fin m) := ClassifyingDiagram.FinGeometry.projection i

variable (B) (X) (L : Projections Y) (f : Based X.arity Y.arity)

abbrev Piece (i : Fin Y.arity) := operations B X (L.target i) (f.seq (πmap i))

def select (i : Fin Y.arity) : Labels B Y.arity →+ Labels B 1 where
  toFun x _ := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def project (i : Fin Y.arity) : operations B X Y f ⟶ Piece B X L f i :=
  nerveMap (Track.along (fun u => L.split X f u i) (select (Y := Y) B i))

theorem leg_cocartesian (i : Fin Y.arity) :
    IsCocartesianEdge (p q A B) (liftEdge B (L.leg i)) :=
  cocartesian B ((cocart _).1 (L.cocart i))

/-- The map of operation spaces is actual whiskering by the chosen lift,
including on the loop labels. -/
theorem post (i : Fin Y.arity) :
    project B X L f i ≫ incl B X (L.target i) (f.seq (πmap i)) =
      incl B X Y f ≫ eHomWhiskerRight SSet.{0}
        (ForgetEnrichment.homOf SSet.{0} (arrow B (L.leg i)))
        (ForgetEnrichment.of SSet.{0} (tag B X)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro t
  refine Track.ext_chain (fun _ => rfl) ?_
  intro j k a
  funext l
  have el : l = (0 : Fin 1) := Subsingleton.elim _ _
  subst l
  change (t.map a).label i = (push (L.leg i).base (t.map a).label + 0 : Labels B 1) 0
  rw [add_zero, L.base, projection_action]

def assembleChain (d : SimplexCategoryᵒᵖ) (t : ∀ i, (Piece B X L f i).obj d) :
    ComposableArrows (Ops B X Y f) d.unop.len where
  obj k := ⟨(L.operations X f).symm (fun i => ((t i).obj k).val)⟩
  map g := ⟨fun i => ((t i).map g).label 0,
    congrArg (L.operations X f).symm (funext fun i => ((t i).map g).same)⟩
  map_id j := by
    apply Track.Cell.ext
    funext i
    change ((t i).map (𝟙 j)).label 0 = 0
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp g h := by
    apply Track.Cell.ext
    funext i
    change ((t i).map (g ≫ h)).label 0 = ((t i).map g).label 0 + ((t i).map h).label 0
    rw [CategoryTheory.Functor.map_comp, Track.comp_label]
    rfl

def degree (d : SimplexCategoryᵒᵖ) :
    (operations B X Y f).obj d ≃ (∀ i, (Piece B X L f i).obj d) where
  toFun t i := (project B X L f i).app d t
  invFun := assembleChain B X L f d
  left_inv t := Track.ext_chain (fun k => (L.operations X f).symm_apply_apply (t.obj k).val)
    (fun _ => rfl)
  right_inv t := by
    funext i
    refine Track.ext_chain (fun k =>
      congrFun ((L.operations X f).apply_symm_apply (fun l => ((t l).obj k).val)) i) ?_
    intro j k a
    funext l
    have el : l = (0 : Fin 1) := Subsingleton.elim _ _
    subst l
    rfl

def productLimit : IsLimit (Fan.mk (operations B X Y f) (project B X L f)) :=
  Mapping.asProduct (project B X L f) (degree B X L f) (fun _ _ _ => rfl)

/-- HA 2.1.1.10(2) in the enriched presentation, for any chosen projections. -/
def decomposition : operations B X Y f ≅ ∏ᶜ Piece B X L f :=
  IsLimit.conePointUniqueUpToIso (productLimit B X L f)
    (limit.isLimit (Discrete.functor (Piece B X L f)))

theorem decomposition_π (i : Fin Y.arity) :
    (decomposition B X L f).hom ≫ Pi.π (Piece B X L f) i = project B X L f i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productLimit B X L f)
    (limit.isLimit (Discrete.functor (Piece B X L f))) ⟨i⟩

namespace Binary

abbrev two (A : Type) : ListObj True A := ⟨2,0⟩
abbrev one (A : Type) : ListObj True A := direct (two A) fold

def merge (A : Type) [AddCommGroup A] : Projections.Ops (two A) (one A) fold :=
  ⟨FinLifts.lift (two A) (f := fold) (.inl trivial),rfl⟩

/-- A nonidentity loop in the binary operation space over the active fold. -/
theorem loop : ClassifyingDiagram.Higher.hasLoop
    (operations (ZMod 2) (two ℤ) (one ℤ) fold) :=
  operations_loop (merge ℤ) 0

variable {X : ListObj True A} {n m : ℕ}

def whiskerRight (B : Type) [AddCommGroup B] (X : ListObj True A) (f : Based 2 m) :
    space B X (two A) ⟶ space B X (direct (two A) f) :=
  eHomWhiskerRight SSet.{0}
    (ForgetEnrichment.homOf SSet.{0} (arrow B (FinLifts.lift (two A) (f := f) (.inl trivial))))
    (ForgetEnrichment.of SSet.{0} (tag B X))

theorem action (f : Based 2 m) (v : ComposableArrows (Hom B X (two A)) n)
    {i j : Fin (n+1)} (g : i ⟶ j) :
    ((((whiskerRight B X f).app (op ⦋n⦌)) v).map g).label = push f (v.map g).label :=
  add_zero _

theorem add (v : ComposableArrows (Hom B X (two A)) n)
    {i j : Fin (n+1)} (g : i ⟶ j) :
    ((((whiskerRight B X fold).app (op ⦋n⦌)) v).map g).label 0 =
      (v.map g).label 0 + (v.map g).label 1 := by
  rw [action, fold_action]

abbrev center : Hom (ZMod 2) (two ℤ) (two ℤ) := ⟨𝟙 _⟩

def generatorEdge : ComposableArrows (Hom (ZMod 2) (two ℤ) (two ℤ)) 1 :=
  ComposableArrows.mk₁ (show center ⟶ center from ⟨generator,rfl⟩)

/-- The transposition moves the label of a specific loop at the identity. -/
theorem moved :
    ((((whiskerRight (ZMod 2) (two ℤ) swap).app (op ⦋1⦌)) generatorEdge).hom).label ≠
      generatorEdge.hom.label := by
  change push swap generator + 0 ≠ generator
  rw [add_zero]
  exact FinGeometry.moved

end Binary

end
end RSTT.OperadGeometry.Higher
