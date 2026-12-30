import ModalUniverses.Parametricity
import ModalUniverses.Naturality

/-! Evaluate the raw naturality scheme and its specialization. A raw
operation is supplied at slot 5. Slot 6 is a witness to the naturality
square at k. We realize the premise for arbitrary families of maps k
using directed transport, then evaluate the derived program. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

namespace CodesModel
open RSTT.ModalSTT
open RSTT.ModalSTT.Universe (S Points arrows family op proof Test WithNatural)
variable (f : Val poly.{u}) (k : Val atLast.{u})

def special : Val atLast.{u} := arg.pull (World.proj atPoint)
def witness : Val (square (twice f) k) := Classical.choice (natural _ _)

def env : Nat → Value.{u+1}
| 5 => .m empty poly f
| 6 => .m pairCtx _ (witness f k)
| 7 => .m oneMore _ k
| n => environment n

local notation "ev" => eval (env f k)

theorem empty_eq : ev Raw.empty = .c empty := run_empty
theorem base_eq : ev Universe.base = .c base := by
  change run .ext [ev Raw.empty, Value.t empty spaces] = _
  rw [empty_eq]; exact run_ext _ _

theorem ctx_eq : ev Universe.ctx = .c pairCtx := by
  change run .ext [ev Universe.base, Value.t base points] = _
  rw [base_eq]; exact run_ext _ _

theorem proj_eq : ev (.drop Universe.base Points) = .s pairCtx base (World.proj points) := by
  change run .drop [ev Universe.base, Value.t base points] = _
  rw [base_eq]; exact run_drop _ _

theorem fiber_eq : ev Universe.fiber = .t pairCtx atPoint := by
  change run .pull [ev Universe.ctx,ev Universe.base,ev (.drop Universe.base Points),
    Value.t base points] = _
  rw [ctx_eq,base_eq,proj_eq]; exact run_pull _ _ _ _

theorem arg_eq : ev Universe.argument = .m pairCtx atPoint arg := by
  change run .var [ev Universe.base, Value.t base points] = _
  rw [base_eq]; exact run_var _ _

theorem arrows_eq : ev arrows = .t base transformations := by
  change run .pi [ev Universe.base, Value.t base points,ev Universe.fiber] = _
  rw [base_eq, fiber_eq]; exact run_pi _ _ _

theorem family_eq : ev family = .t empty poly := by
  change run .pi [ev Raw.empty, Value.t empty spaces, ev arrows] = _
  rw [empty_eq,arrows_eq]; exact run_pi _ _ _

theorem body_eq : ev (Universe.body op) = .m pairCtx atPoint (twice f) := by
  change run .app [ev Universe.base, Value.t base points,ev Universe.fiber,
    run .app [ev Raw.empty, Value.t empty spaces,ev arrows,Value.m empty poly f]] = _
  rw [base_eq,fiber_eq,empty_eq,arrows_eq,run_app empty spaces transformations f]
  exact run_app _ _ _ _

theorem more_eq : ev Universe.next = .c oneMore := by
  change run .ext [ev Universe.ctx,ev Universe.fiber] = _
  rw [ctx_eq,fiber_eq]; exact run_ext _ _

theorem last_eq : ev Universe.last = .t oneMore atLast := by
  change run .pull [ev Universe.next,ev Universe.ctx,run .drop [ev Universe.ctx,
    ev Universe.fiber],ev Universe.fiber] = _
  rw [more_eq,ctx_eq,fiber_eq,run_drop]; exact run_pull _ _ _ _

theorem constant_eq : ev Universe.constant = .m oneMore atLast special := by
  change run .term [ev Universe.next,ev Universe.ctx,run .drop [ev Universe.ctx,ev Universe.fiber],
    ev Universe.fiber,ev Universe.argument] = _
  rw [more_eq,ctx_eq,fiber_eq,arg_eq,run_drop]; exact run_term _ _ _ _ _

variable {r v : Raw} {x : Val atPoint.{u}}
theorem apply_eq (hr : ev r = .m oneMore atLast k) (hv : ev v = .m pairCtx atPoint x) :
    ev (Universe.act r v) = .m pairCtx atPoint (act k x) := by
  change run .term [ev Universe.ctx,ev Universe.next,run .graph [ev Universe.ctx,ev Universe.fiber,
    ev v],ev Universe.last,ev r] = _
  rw [ctx_eq,more_eq,fiber_eq,last_eq,hr,hv,run_graph]
  exact run_term _ _ _ _ _

theorem square_eq (hr : ev r = .m oneMore atLast k) :
    ev (Universe.naturalAt op r) = .t pairCtx (square (twice f) k) := by
  change run .path [ev Universe.ctx,ev Universe.fiber,
    run .term [ev Universe.ctx,ev Universe.ctx,
      run .pair [ev Universe.ctx,ev Universe.base,ev (.drop Universe.base Points),Value.t base points,
        ev (Universe.act r Universe.argument)],ev Universe.fiber,ev (Universe.body op)],
    ev (Universe.act r (Universe.body op))] = _
  rw [ctx_eq,base_eq,proj_eq,fiber_eq,body_eq,apply_eq f k hr (arg_eq f k),
    apply_eq f k hr (body_eq f k),run_pair pairCtx base (World.proj points) points (act k arg),
    run_term]
  exact run_path _ _ _ _

theorem test : Models Test (env f k) := by
  intro j hj
  cases hj with
  | operation =>
    simp only [Fact.map, empty_eq, family_eq]
    exact Holds.m _ _ f
  | base h =>
    have u : ev (.ext .empty Universe.U) = .c types := by
      change run .ext [ev Raw.empty,Value.t empty ordinary] = _
      rw [empty_eq]; exact run_ext _ _
    cases h with
    | u => simp only [Fact.map, empty_eq]; exact Holds.t _ ordinary
    | s => simp only [Fact.map, empty_eq]; exact Holds.t _ spaces
    | el => simp only [Fact.map,u]; exact Holds.t _ decode
    | points =>
      change Holds (.t (ev Universe.base) (.t base points))
      rw [base_eq]; constructor
    | inclusion =>
      change Holds (.m (ev Universe.base)
        (run .pull [ev Universe.base,ev Raw.empty,
          run .terminal [ev Universe.base],.t empty ordinary]) (.m base _ inclusion))
      rw [base_eq, empty_eq, run_terminal, run_pull]
      exact Holds.m base _ inclusion

theorem with_square (hr : ev r = .m oneMore atLast k) :
    Models (WithNatural r) (env f k) := by
  intro j hj
  cases hj with
  | prior h => exact test f k _ h
  | square =>
    simp only [Fact.map, ctx_eq,square_eq f k hr]
    exact Holds.m _ _ (witness f k)

/-- The generic map at slot 7 may vary over both the code and its first point. -/
theorem generic_square : Models (WithNatural (.atom 7)) (env f k) :=
  with_square f k rfl

theorem specialized : Models (WithNatural Universe.constant) (env f special) :=
  with_square f special (constant_eq f special)

def pointwise (t : Val poly.{u}) := TypeOver.pi spaces
  (TypeOver.pi points (TypeOver.identity atPoint (twice t) arg))

theorem identity_eq : ev (Universe.identity op) = .t empty (pointwise f) := by
  change run .pi [ev Raw.empty,.t empty spaces,
    run .pi [ev Universe.base,.t base points,run .path [ev Universe.ctx,
      ev Universe.fiber,ev (Universe.body op),ev Universe.argument]]] = _
  rw [base_eq,empty_eq,ctx_eq,fiber_eq,body_eq,arg_eq,run_path,run_pi,run_pi]; rfl

theorem lemma72 : ∃ v : Val (pointwise f),
    eval (env f special) Universe.program = .m empty (pointwise f) v := by
  have h := sound (specialized f) Universe.lemma72
  simp only [Fact.map,empty_eq,identity_eq] at h
  generalize eval _ Universe.program = w at h ⊢
  cases h
  exact ⟨_,rfl⟩

end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved

/-! Convert the pointwise result to equality of the two polymorphic
functions in the very same identity display as the one used by based J. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

open RSTT.Simplicial.UniverseExtension Inverse
namespace CodesModel
variable {X : Double.{u}} {A : TypeOver X}

theorem deformation_of_path {x y : A.Value} (z : (TypeOver.identity A x y).Value) :
    ∃ h : Deformation x.map y.map, A.d.p.comp h.run = A.name.comp (fst _ Vertical.interval) := by
  obtain ⟨k,hk,_⟩ := compare_paths (paths_valid A.d) (Vertical.valid A.d.ok)
  let v := k.comp z.map
  have e : (Vertical.paths A.d.p).q.comp v = endpoints x y :=
    (congrArg (fun f => Hom.comp f z.map) hk).trans z.lies
  let r := Vertical.path A.d.p
  let w := uncurry (r.comp v)
  have h₀ : w.comp (V.endpoint X 0) = x.map := congrArg (Sec.drop _ _).comp e
  have h₁ : w.comp (V.endpoint X 1) = y.map := congrArg (Sec.var _ _).map.comp e
  refine ⟨⟨w,h₀,h₁⟩,?_⟩
  have j : (Vertical.projection A.d.p).comp v = A.name :=
    (congrArg (fun f => Hom.comp f v) (Vertical.over_base A.d.p 0).symm).trans
      ((congrArg A.d.p.comp h₀).trans x.lies)
  have t : (postAt Vertical.interval A.d.p).comp (r.comp v) =
      (Vertical.constant A.d.V Vertical.interval).comp A.name :=
    (congrArg (fun d => Hom.comp d v) (Sec.var (postAt Vertical.interval A.d.p)
      (Vertical.constant A.d.V Vertical.interval)).lies).trans
      (congrArg (Vertical.constant A.d.V Vertical.interval).comp j)
  exact (congrArg uncurry t).trans (congrArg (fun r => Hom.comp r (over A.name Vertical.interval))
    (uncurry_curry (fst A.d.V Vertical.interval)))

variable {B : TypeOver A.total}

theorem path_lam {x y : B.Value} (z : (TypeOver.identity B x y).Value) :
    Nonempty (TypeOver.identity (TypeOver.pi A B) (Split.lam x) (Split.lam y)).Value := by
  obtain ⟨h,v⟩ := deformation_of_path z
  let g := fst X Vertical.interval
  let l := lift A.d.p A.name g
  let k : Hom (A.pull g).total (prod A.total Vertical.interval) :=
    pair l ((snd X Vertical.interval).comp (A.pull g).projection)
  let b : (B.pull l).Value := ⟨h.run.comp k,congrArg (fun d => Hom.comp d k) v⟩
  let w := Split.lam b
  have end_at (i : Fin 2) (s : B.Value) (e : h.run.comp (V.endpoint _ i) = s.map) :
      w.map.comp (V.endpoint _ i) = (Split.lam s).map := by
    have eq : b.pull (lift A.d.p (A.name.comp g) (V.endpoint X i)) = s := Sec.ext e
    exact (lam_natural b (V.endpoint X i)).symm.trans (congrArg (fun t : B.Value =>
      (Split.lam t).map) eq)
  apply path_of_deformation (A:=TypeOver.pi A B) _ _
    ⟨w.map,end_at _ x h.start,end_at _ y h.finish⟩
  exact w.lies.trans (Split.name_pull B.name g)

def identityOp : Val poly.{u} := Split.lam (Split.lam arg.{u})

theorem op_eta (f : Val poly.{u}) :
    Split.lam (Split.lam (twice f)) = f := by
  unfold twice
  rw [piEta]
  exact piEta (b:=transformations.name) f

theorem extensional (f : Val poly.{u}) (p : Val (pointwise f)) :
    Nonempty (TypeOver.identity poly f identityOp).Value := by
  let C := TypeOver.identity atPoint (twice f) arg
  let D := TypeOver.pi points C
  let r : Val C := applyAt C.name (applyAt D.name p)
  obtain ⟨h⟩ := path_lam (A:=points) (B:=atPoint) (x:=twice f) (y:=arg) r
  have e := path_lam (A:=spaces) (B:=transformations) (x:=Split.lam (twice f))
    (y:=Split.lam arg) h
  rw [op_eta f] at e
  exact e

theorem equality (f : Val poly.{u}) : Nonempty (TypeOver.identity poly f identityOp).Value := by
  obtain ⟨p,_⟩ := lemma72 f
  exact extensional f p

end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
