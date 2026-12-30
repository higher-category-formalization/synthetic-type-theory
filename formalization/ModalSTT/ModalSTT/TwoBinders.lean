import ModalSTT.Counit
import ModalSTT.Regularity

/-!
The context of based paths and the ordinary telescope Γ, y : A, p : Id(x,y).
The first variable is a genuine extension by A, whose name need only agree
propositionally with the image of the section x. Both maps commute with
substitution. The eliminator uses the same generic solution as contextual J.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3800

variable (G : World.{u}) (A : Fam G) (x : Val A)

def second : Fam (G.extend A) :=
  TypeOver.identity (A.pull (proj A)) (x.pull (proj A)) (top A)

def context : World.{u} := (G.extend A).extend (second G A x)

def forget : Arr (context G A x) G :=
  (proj A).comp (proj (second G A x))

/-- The endpoint as the first variable, recovered from the generic path. -/
def endpoint : Arr (G.based A x) (G.extend A) :=
  Sec.extend (Sec.drop _ _) ⟨(paths A.d).target.comp (Sec.var _ _).map, by
    apply Hom.ext
    intro m n z
    exact (((paths A.d).q.app z.val.2).property.trans
      (congrArg A.d.p.app z.property)).trans (Hom.at x.lies z.val.1)⟩

def separate : Arr (G.based A x) (context G A x) :=
  Sec.extend (endpoint G A x) ⟨(Sec.var _ _).map,
    Hom.ext fun z => Subtype.ext (Prod.ext z.property rfl)⟩

def combine : Arr (context G A x) (G.based A x) :=
  Sec.extend (forget G A x) ⟨(top (second G A x)).map,by
    apply Hom.ext
    intro m n z
    exact congrArg Prod.fst (congrArg Subtype.val z.property)⟩

theorem combine_separate :
    (combine G A x).comp (separate G A x) = .id _ := rfl

theorem separate_combine :
    (separate G A x).comp (combine G A x) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl
    (congrArg (fun t => t.val.2) z.property))) rfl)

def atPath (y : Val A) (p : Val (TypeOver.identity A x y)) : Arr G (context G A x) :=
  pairSub (G:=G) (D:=G.extend A) (graph y) (second G A x) p

theorem combine_at (y : Val A) (p : Val (TypeOver.identity A x y)) :
    (combine G A x).comp (atPath G A x y p) = G.toBased A x y p := rfl

theorem separate_at (y : Val A) (p : Val (TypeOver.identity A x y)) :
    (separate G A x).comp (G.toBased A x y p) = atPath G A x y p :=
  congrArg (fun k => Hom.comp k (atPath G A x y p)) (separate_combine G A x)

def origin := atPath G A x x (G.reflexivity A x)

theorem separate_center :
    (separate G A x).comp (G.center A x) = origin G A x :=
  separate_at G A x x (G.reflexivity A x)

variable {D : World.{u}} (f : Arr D G)

def rebase : Arr (context D (A.pull f) (x.pull f)) (context G A x) :=
  raise (raise f A) (second G A x)

theorem separate_natural :
    (rebase G A x f).comp (separate D (A.pull f) (x.pull f)) =
      (separate G A x).comp (G.shiftPath A x f) := rfl

theorem combine_natural :
    (combine G A x).comp (rebase G A x f) =
      (G.shiftPath A x f).comp (combine D (A.pull f) (x.pull f)) := rfl

theorem atPath_natural (y : Val A) (p : Val (TypeOver.identity A x y)) :
    (rebase G A x f).comp (atPath D (A.pull f) (x.pull f) (y.pull f) (p.pull f)) =
      (atPath G A x y p).comp f := rfl

variable (C : Fam (context G A x)) (d : Val (C.pull (origin G A x)))

def branch : Val ((C.pull (separate G A x)).pull (G.center A x)) :=
  ⟨d.map, d.lies.trans (congrArg C.name.comp (separate_center G A x).symm)⟩

def eliminate : Val C :=
  let v := G.pathInd A x (C.pull (separate G A x)) (branch G A x C d)
  ⟨v.map.comp (combine G A x),
    (congrArg (fun h => Hom.comp h (combine G A x)) v.lies).trans
      (congrArg C.name.comp (separate_combine G A x))⟩

theorem restrict :
    (eliminate G A x C d).pull (separate G A x) =
      G.pathInd A x (C.pull (separate G A x)) (branch G A x C d) := rfl

theorem beta : (eliminate G A x C d).pull (origin G A x) = d := by
  have b := G.pathInd_beta A x (C.pull (separate G A x)) (branch G A x C d)
  have e := congrArg Sec.map b
  exact Sec.ext e

theorem natural :
    eliminate D (A.pull f) (x.pull f) (C.pull (rebase G A x f)) (d.pull f) =
      (eliminate G A x C d).pull (rebase G A x f) := by
  have h := G.pathInd_natural A x (C.pull (separate G A x)) (branch G A x C d) f
  exact Sec.ext (congrArg (fun z => z.map.comp
    (combine D (A.pull f) (x.pull f))) h)

private def aligned (T : Display admissible.{u}) (a : Hom G.obj T.V)
    (z : Hom G.obj T.E) (h : T.p.comp z = a)
    (M : Fam (context G ⟨T,a⟩ ⟨z,h⟩))
    (v : Val (M.pull (origin G ⟨T,a⟩ ⟨z,h⟩))) : Val M := by
  cases h
  exact Paths.induction (basedJ T M.d) (a:=z) (C:=M.name)
    (branch G ⟨T,T.p.comp z⟩ ⟨z,rfl⟩ M v)

/-- The split two-binder implementation uses the composite display name
p ∘ x for the first binder. Align it with the name of A using x.lies. -/
def splitJ : Val C := aligned G A.d A.name x.map x.lies C d

private theorem aligned_eq (T : Display admissible.{u}) (a : Hom G.obj T.V)
    (z : Hom G.obj T.E) (h : T.p.comp z = a)
    (M : Fam (context G ⟨T,a⟩ ⟨z,h⟩))
    (v : Val (M.pull (origin G ⟨T,a⟩ ⟨z,h⟩))) :
    eliminate G ⟨T,a⟩ ⟨z,h⟩ M v = aligned G T a z h M v := by
  cases h
  rfl

theorem agrees : eliminate G A x C d = splitJ G A x C d :=
  aligned_eq G A.d A.name x.map x.lies C d

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders

/-! The direction from two binders to the based context is derivable.
For the reverse direction we expose a substitution and its two equations
as local signature premises. No primitive rule is added. -/
namespace RSTT.ModalSTT.TwoBinders

open Derives
variable {th : ModalTheory} {g a x s c d : Raw}

def second (g a x : Raw) :=
  let h := Raw.ext g a
  Raw.path h (.pull h g (.drop g a) a) (.term h g (.drop g a) a x) (.var g a)

def context (g a x : Raw) := Raw.ext (.ext g a) (second g a x)

def combine (g a x : Raw) :=
  let h := Raw.ext g a
  let u := Raw.pull h g (.drop g a) a
  let v := Raw.term h g (.drop g a) a x
  let i := second g a x
  let t := context g a x
  let q := Raw.drop h i
  let w := Raw.pull t h q u
  let z := Raw.term t h q u v
  let r := Raw.endPath t w z (.term t h q u (.var g a)) (.var h i)
  Raw.compose t (.based h u v) (.based g a x)
    (.compose t (.based t w z) (.based h u v) r (.shiftPath t h q u v))
    (.shiftPath h g (.drop g a) a x)

section
variable (hg : Derives th (.c g)) (ha : Derives th (.t g a)) (hx : Derives th (.m g a x))
include hg ha hx

theorem second_typed : Derives th (.t (.ext g a) (second g a x)) :=
  .path (.ext hg ha) (.pull (.ext hg ha) hg (.drop hg ha) ha)
    (.term (.ext hg ha) hg (.drop hg ha) ha hx) (.var hg ha)

theorem context_typed : Derives th (.c (context g a x)) :=
  .ext (.ext hg ha) (second_typed hg ha hx)

theorem combine_typed : Derives th (.s (context g a x) (.based g a x) (combine g a x)) := by
  have h := ext hg ha
  have p := drop hg ha
  have u := pull h hg p ha
  have v := term h hg p ha hx
  have y := var hg ha
  have i := second_typed hg ha hx
  have t := context_typed hg ha hx
  have q := drop h i
  have w := pull t h q u
  have z := term t h q u v
  have r := convM (var h i) (.refl _) (pathPull t h q u v y).symm (.refl _)
  have j := endPath t w z (term t h q u y) r
  exact .compose t (.based h u v) (.based hg ha hx)
    (.compose t (.based t w z) (.based h u v) j (.shiftPath t h q u v))
    (.shiftPath h hg p ha hx)

end

/-- Local assumptions at a specified base point. Only s and its two
equations need to be supplied beyond the original parameters. -/
structure Comparison (th : ModalTheory) (g a x s : Raw) : Prop where
  base : Derives th (.c g)
  type : Derives th (.t g a)
  point : Derives th (.m g a x)
  separate : Derives th (.s (.based g a x) (context g a x) s)
  combine_separate : Derives th (.eq
    (.compose (.based g a x) (context g a x) (.based g a x) s (combine g a x))
    (.id (.based g a x)))
  separate_combine : Derives th (.eq
    (.compose (context g a x) (.based g a x) (context g a x) (combine g a x) s)
    (.id (context g a x)))

def origin (g a x s : Raw) :=
  Raw.compose g (.based g a x) (context g a x) (.center g a x) s

def eliminate (g a x s c d : Raw) :=
  let m := Raw.pull (.based g a x) (context g a x) s c
  Raw.term (context g a x) (.based g a x) (combine g a x) m (.indPath g a x m d)

namespace Comparison
variable (v : Comparison th g a x s)
include v

theorem basepoint : Derives th (.s g (context g a x) (origin g a x s)) :=
  .compose v.base (.based v.base v.type v.point) (context_typed v.base v.type v.point)
    (.center v.base v.type v.point) v.separate

variable (hc : Derives th (.t (context g a x) c))
  (hd : Derives th (.m g (.pull g (context g a x) (origin g a x s) c) d))
include hc hd

theorem branch :
    Derives th (.m g (.pull g (.based g a x) (.center g a x)
      (.pull (.based g a x) (context g a x) s c)) d) :=
  .convM hd (.refl _) (pullComp v.base (.based v.base v.type v.point)
    (.center v.base v.type v.point) (context_typed v.base v.type v.point)
    v.separate hc).symm (.refl _)

omit hd in
theorem motive :
    Derives th (.eq (.pull (context g a x) (.based g a x) (combine g a x)
      (.pull (.based g a x) (context g a x) s c)) c) := by
  have t := context_typed v.base v.type v.point
  have b := based v.base v.type v.point
  have p := combine_typed v.base v.type v.point
  exact (pullComp t b p t v.separate hc).trans ((congr .pull [context g a x,context g a x] [c] v.separate_combine).trans
    (pullId t hc))

theorem typed : Derives th (.m (context g a x) c (eliminate g a x s c d)) := by
  have t := context_typed v.base v.type v.point
  have b := based v.base v.type v.point
  have p := combine_typed v.base v.type v.point
  have m := pull b t v.separate hc
  have j := indPath v.base v.type v.point m (v.branch hc hd)
  exact .convM (term t b p m j) (.refl _) (v.motive hc) (.refl _)

theorem beta : Derives th (.eq (.term g (context g a x) (origin g a x s) c
    (eliminate g a x s c d)) d) := by
  have t := context_typed v.base v.type v.point
  have b := based v.base v.type v.point
  have e := center v.base v.type v.point
  have p := combine_typed v.base v.type v.point
  have m := pull b t v.separate hc
  have j := indPath v.base v.type v.point m (v.branch hc hd)
  let z := Raw.pull (.based g a x) (context g a x) s c
  have k := (assoc v.base b e t v.separate b p).trans
    ((congr .compose [g,.based g a x,.based g a x,.center g a x] [] v.combine_separate).trans
      (leftId v.base b e))
  exact (congr .term [g,context g a x,origin g a x s] [eliminate g a x s c d]
    (v.motive hc).symm).trans ((termComp v.base t v.basepoint b p m j).trans
      ((congr .term [g,.based g a x] [z,.indPath g a x z d] k).trans
        (indBeta v.base v.type v.point m (v.branch hc hd))))

end Comparison

/-- A scoped extension of an arbitrary theory. To use a fresh atom for
s, choose a slot outside the declarations of th. -/
inductive Extend (th : ModalTheory) (g a x s : Raw) : ModalTheory where
| prior {j} : th j → Extend th g a x s j
| separate : Extend th g a x s (.s (.based g a x) (context g a x) s)
| combine_separate : Extend th g a x s (.eq
    (.compose (.based g a x) (context g a x) (.based g a x) s (combine g a x))
    (.id (.based g a x)))
| separate_combine : Extend th g a x s (.eq
    (.compose (context g a x) (.based g a x) (context g a x) (combine g a x) s)
    (.id (context g a x)))

theorem extension (hg : Derives th (.c g)) (ha : Derives th (.t g a))
    (hx : Derives th (.m g a x)) (s : Raw) : Comparison (Extend th g a x s) g a x s :=
  ⟨hg.weaken (fun _ => Extend.prior),ha.weaken (fun _ => Extend.prior),
    hx.weaken (fun _ => Extend.prior),.hyp .separate,.hyp .combine_separate,.hyp .separate_combine⟩

theorem extension_regular (h : Regular th) (hg : Derives th (.c g)) (ha : Derives th (.t g a))
    (hx : Derives th (.m g a x)) (s : Raw) : Regular (Extend th g a x s) := by
  have w : ∀ i, th i → Extend th g a x s i := fun _ => Extend.prior
  intro j hj
  cases hj with
  | prior hj =>
    have p := h _ hj
    cases j with
    | c | eq => trivial
    | t | m => exact Derives.weaken w p
    | s => exact ⟨Derives.weaken w p.1,Derives.weaken w p.2⟩
  | separate =>
    exact ⟨(based hg ha hx).weaken w,(context_typed hg ha hx).weaken w⟩
  | combine_separate | separate_combine => trivial

/-- Reserve slot zero even in theories with infinitely many declarations.
This acts on atoms only. Context variables remain projections. -/
def next (n : Nat) := Raw.atom (n+1)
noncomputable def shift := Raw.subst next
inductive Reserve (th : ModalTheory) : ModalTheory where
| old {j} : th j → Reserve th (j.map shift)

def scope (th : ModalTheory) (g a x : Raw) :=
  Extend (Reserve th) (shift g) (shift a) (shift x) (.atom 0)

theorem renamed : Interprets th (Reserve th) next := fun _ h => .hyp (.old h)

theorem scoped_comparison (hg : Derives th (.c g)) (ha : Derives th (.t g a))
    (hx : Derives th (.m g a x)) :
    Comparison (scope th g a x) (shift g) (shift a) (shift x) (.atom 0) :=
  extension (g:=shift g) (a:=shift a) (x:=shift x)
    (hg.instantiate renamed) (ha.instantiate renamed) (hx.instantiate renamed) _

theorem scoped_regular (h : Regular th) (hg : Derives th (.c g)) (ha : Derives th (.t g a))
    (hx : Derives th (.m g a x)) : Regular (scope th g a x) := by
  refine extension_regular ?_ (hg.instantiate renamed) (ha.instantiate renamed)
    (hx.instantiate renamed) _
  intro j hj
  cases hj with
  | @old i hi =>
    have p := h _ hi
    cases i with
    | c | eq => trivial
    | t | m => exact Derives.instantiate renamed p
    | s => exact ⟨Derives.instantiate renamed p.1,Derives.instantiate renamed p.2⟩

end RSTT.ModalSTT.TwoBinders

/-! Evaluate the syntactic comparison, its two equations and the derived
eliminator. Reserving slot zero preserves the old interpretation. -/
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Families RSTT.Simplicial.Split RSTT.ModalSTT
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3800

private theorem run_pulled {G D : World.{u}} (A : Fam D)
    (x y : Val A) (f : Arr G D) (p : Val ((TypeOver.identity A x y).pull f)) :
    run .endPath [.c G, .t G (A.pull f), .m G (A.pull f) (x.pull f),
      .m G (A.pull f) (y.pull f), .m G ((TypeOver.identity A x y).pull f) p] =
      .s G (G.based (A.pull f) (x.pull f))
        (G.toBased (A.pull f) (x.pull f) (y.pull f) p) :=
  run_endPath _ _ _ _ _

variable (G : World.{u}) (A : Fam G) (x : Val A)
  {ρ : Nat → Value.{u}} {g a z s : Raw}
  (hg : eval ρ g = .c G) (ha : eval ρ a = .t G A) (hx : eval ρ z = .m G A x)
include hg ha hx

theorem eval_context : eval ρ (ModalSTT.TwoBinders.context g a z) =
    .c (context G A x) := by
  unfold eval at *
  simp only [ModalSTT.TwoBinders.context, ModalSTT.TwoBinders.second, Raw.ext,
    Raw.path, Raw.pull, Raw.term, Raw.drop, Raw.var, Raw.fold_call,
    List.map_cons, List.map_nil, hg, ha, hx, run_ext, run_path, run_pull, run_term, run_drop,
    run_var]
  rfl

theorem eval_combine : eval ρ (ModalSTT.TwoBinders.combine g a z) =
    .s (context G A x) (G.based A x) (combine G A x) := by
  unfold eval at *
  simp only [ModalSTT.TwoBinders.combine, ModalSTT.TwoBinders.context, ModalSTT.TwoBinders.second,
    Raw.ext, Raw.path, Raw.pull, Raw.term, Raw.drop, Raw.var, Raw.based, Raw.compose,
    Raw.endPath, Raw.shiftPath, Raw.fold_call, List.map_cons, List.map_nil,
    hg, ha, hx, run_ext, run_path, run_pull, run_term, run_drop, run_var,
    run_based, run_compose, run_pulled, run_shiftPath]
  rfl

variable (hs : eval ρ s = .s (G.based A x) (context G A x) (separate G A x))
include hs

theorem models {th : ModalTheory} (h : Models th ρ) :
    Models (ModalSTT.TwoBinders.Extend th g a z s) ρ := by
  have e := eval_context G A x hg ha hx
  have j := eval_combine G A x hg ha hx
  have b : eval ρ (.based g a z) = .c (G.based A x) := by
    change run .based [eval ρ g,eval ρ a,eval ρ z] = _
    rw [hg,ha,hx,run_based]
  intro i hi
  cases hi with
  | prior p => exact h _ p
  | separate =>
    simp only [Fact.map,b,e,hs]
    constructor
  | combine_separate =>
    change Holds (.eq (run .compose [eval ρ (.based g a z), eval ρ (ModalSTT.TwoBinders.context g a z),
      eval ρ (.based g a z),eval ρ s,eval ρ (ModalSTT.TwoBinders.combine g a z)])
      (run .id [eval ρ (.based g a z)]))
    rw [b,e,hs,j,run_compose,run_id,combine_separate]
    constructor
  | separate_combine =>
    change Holds (.eq (run .compose [eval ρ (ModalSTT.TwoBinders.context g a z),
      eval ρ (.based g a z),eval ρ (ModalSTT.TwoBinders.context g a z),
      eval ρ (ModalSTT.TwoBinders.combine g a z),eval ρ s])
      (run .id [eval ρ (ModalSTT.TwoBinders.context g a z)]))
    rw [b,e,hs,j,run_compose,run_id,separate_combine]
    constructor

theorem eval_eliminate {m v : Raw} (C : Fam (context G A x)) (d : Val (C.pull (origin G A x)))
    (hm : eval ρ m = .t (context G A x) C)
    (hv : eval ρ v = .m G (C.pull (origin G A x)) d) :
    eval ρ (ModalSTT.TwoBinders.eliminate g a z s m v) =
      .m (context G A x) C (eliminate G A x C d) := by
  have e := eval_context G A x hg ha hx
  have j := eval_combine G A x hg ha hx
  have b : eval ρ (.based g a z) = .c (G.based A x) := by
    change run .based [eval ρ g,eval ρ a,eval ρ z] = _
    rw [hg,ha,hx,run_based]
  have d' : eval ρ v = .m G ((C.pull (separate G A x)).pull (G.center A x))
      (branch G A x C d) := by
    rw [hv]
    exact (holds_section (congrArg C.name.comp (separate_center G A x).symm) rfl).equal
  let M := Raw.pull (.based g a z) (ModalSTT.TwoBinders.context g a z) s m
  have u : eval ρ M = .t (G.based A x) (C.pull (separate G A x)) := by
    change run .pull [eval ρ (.based g a z),eval ρ (ModalSTT.TwoBinders.context g a z),
      eval ρ s,eval ρ m] = _
    rw [b,e,hs,hm,run_pull]
  change run .term [eval ρ (ModalSTT.TwoBinders.context g a z),eval ρ (.based g a z),
    eval ρ (ModalSTT.TwoBinders.combine g a z),eval ρ M,
    run .indPath [eval ρ g,eval ρ a,eval ρ z,eval ρ M,eval ρ v]] = _
  rw [e,b,j,u,hg,ha,hx,d',run_indPath,run_term]
  exact (holds_section (congrArg C.name.comp (separate_combine G A x)) rfl).equal

omit hg ha hx hs in
def reserve (ρ : Nat → Value.{u}) : Nat → Value.{u}
| 0 => .s (G.based A x) (context G A x) (separate G A x)
| n+1 => ρ n

omit hg ha hx hs in
theorem eval_shift (v : Raw) :
    eval (reserve G A x ρ) (ModalSTT.TwoBinders.shift v) = eval ρ v :=
  eval_subst (reserve G A x ρ) ModalSTT.TwoBinders.next v

omit hs in
/-- Extend the environment at the new slot. The equality eval_shift
describes restriction to every pre-existing raw expression. -/
theorem extend_model {th : ModalTheory} (h : Models th ρ) :
    Models (ModalSTT.TwoBinders.scope th g a z) (reserve G A x ρ) := by
  refine models G A x ((eval_shift G A x g).trans hg) ((eval_shift G A x a).trans ha)
    ((eval_shift G A x z).trans hx) rfl ?_
  intro j hj
  cases hj with
  | @old i hi =>
    have p := h _ hi
    cases i <;> simp only [Fact.map,eval_shift] <;> exact p

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders

namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders
open RSTT.ModalSTT

/-- The local inverse is available in an extension of every interpretation
of the original signature, including signatures with no free slots. -/
theorem realize {th : ModalTheory} {g a z : Raw} (hz : Derives th (.m g a z))
    {ρ : Nat → Value.{u}} (h : Models th ρ) :
    ∃ η : Nat → Value.{u}, Models (ModalSTT.TwoBinders.scope th g a z) η ∧
      ∀ v, eval η (ModalSTT.TwoBinders.shift v) = eval ρ v := by
  have d := sound h hz
  change Holds (.m (eval ρ g) (eval ρ a) (eval ρ z)) at d
  generalize hg : eval ρ g = b at d
  generalize ha : eval ρ a = t at d
  generalize hx : eval ρ z = m at d
  cases d with
  | m G A x =>
    exact ⟨reserve G A x ρ, extend_model G A x hg ha hx h, eval_shift G A x⟩

end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.TwoBinders
