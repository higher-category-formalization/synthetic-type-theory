import ModalUniverses.Transfer

/-! GWB 7.2 by the constant endomorphism at a variable point.
The signature contains no naturality premise. Both instances of
function extensionality occur inside the derivation. -/
namespace RSTT.ModalSTT.Directed
open Universe Derives

abbrev Inputs := WithI Test

theorem regular : Regular Inputs := by
  intro j h
  cases h with
  | prior t => exact presupposes (regularTest _ t) (fun _ => WithI.prior)
  | interval => exact Derives.empty
  | endpt => exact Derives.hyp WithI.interval

theorem data : Data Inputs :=
  ⟨.hyp (.prior (.base .s)),.hyp (.prior (.base .points)),.hyp (.prior .operation)⟩

theorem generic : Scope Inputs ctx :=
  ⟨data.c,data.s,data.p,.hyp .interval,fun i => .hyp (.endpt i)⟩

def genericCode : Code generic := ⟨_,.drop data.b data.p⟩
def genericPoint : Pt genericCode := ⟨argument,data.x⟩
def constantAt : Map genericCode genericCode := ⟨constant,data.constant_typed⟩
def endomorphism : Operation Inputs := .poly generic data.f
def idInner := Raw.lam base Points fiber argument
def idOp := Raw.lam .empty S arrows idInner
def conclusion := Raw.path .empty family op idOp

theorem fixes : Proves Inputs ctx (.path ctx fiber (body op) argument) := by
  have h := naturality endomorphism constantAt genericPoint
  have l := congr .path [ctx,fiber] [(constantAt.app (endomorphism.apply genericPoint)).val]
    data.left
  have e := data.constant_at (endomorphism.apply genericPoint).typed
  exact h.convert (l.trans (congr .path [ctx,fiber,body op] [] e))

theorem pointwise : Proves Inputs .empty (identity op) := by
  have q := path data.c data.a data.value data.x
  exact .lam .empty data.s (.pi data.b data.p q) (.lam data.b data.p q fixes)

theorem equality : Proves Inputs .empty conclusion := by
  have arr := pi data.b data.p data.a
  have u := app .empty data.s arr data.f
  have i := lam data.b data.p data.a data.x
  have p := Proves.funext data.b data.p data.a data.value data.x fixes
  have q := p.convert (congr .path [base,arrows] [idInner] (piEta data.b data.p data.a u))
  have h := Proves.funext .empty data.s arr u i q
  exact h.convert (congr .path [.empty,family] [idOp] (piEta .empty data.s arr data.f))

theorem typed : Derives Inputs (.t .empty conclusion) := equality.type regular

end RSTT.ModalSTT.Directed

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Internal
open RSTT.ModalSTT.Universe (S Points arrows family op)

/-- Only the code constants, interval data and operation have values.
Slots 6 and 7, previously used for a square and its map, are absent. -/
def inputs (f : Val poly.{u}) (extra : Nat → Value.{u+1} := fun _ => .bad) : Nat → Value.{u+1}
| 0 => environment 0
| 1 => environment 1
| 2 => environment 2
| 3 => environment 3
| 4 => environment 4
| 5 => .m empty poly f
| 6 => .bad
| 7 => .bad
| 8 => .t empty intervalType
| 9 => .m empty intervalType (endTerm 0)
| 10 => .m empty intervalType (endTerm 1)
| i => extra i

variable (f : Val poly.{u}) (m : Nat → Value.{u+1})
local notation "ev" => eval (inputs f m)

theorem ends (i : Fin 2) : ev (Directed.vertex i) = .m empty intervalType (endTerm i) := by
  fin_cases i <;> rfl

theorem codes : InterpretsCodes (inputs f m) := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem empty_eval : ev Raw.empty = .c empty := run_empty
theorem base_eval : ev Universe.base = .c base := by
  change run .ext [ev Raw.empty,Value.t empty spaces] = _
  rw [empty_eval,run_ext]
theorem ctx_eval : ev Universe.ctx = .c pairCtx := by
  change run .ext [ev Universe.base,Value.t base points] = _
  rw [base_eval,run_ext]
theorem fiber_eval : ev Universe.fiber = .t pairCtx atPoint := by
  change run .pull [ev Universe.ctx,ev Universe.base,
    run .drop [ev Universe.base,.t base points],.t base points] = _
  rw [ctx_eval,base_eval,run_drop,run_pull]
theorem arrows_eval : ev arrows = .t base transformations := by
  change run .pi [ev Universe.base,.t base points,ev Universe.fiber] = _
  rw [base_eval,fiber_eval,run_pi]
theorem poly_eval : ev family = .t empty poly := by
  change run .pi [ev Raw.empty,.t empty spaces,ev arrows] = _
  rw [empty_eval,arrows_eval,run_pi]

theorem model : Models Directed.Inputs (inputs f m) := by
  intro j h
  cases h with
  | interval => simp only [Fact.map,empty_eval]; exact Holds.t _ intervalType
  | endpt i =>
    simp only [Fact.map,empty_eval,ends]
    exact Holds.m _ _ (endTerm i)
  | prior d =>
    cases d with
    | operation => simp only [Fact.map,empty_eval,poly_eval]; exact Holds.m _ _ f
    | base decl =>
      have h : ev (.ext .empty Universe.U) = .c types := by
        change run .ext [ev Raw.empty,Value.t empty ordinary] = _
        rw [empty_eval,run_ext]
      cases decl with
      | u => simp only [Fact.map,empty_eval]; exact Holds.t _ ordinary
      | s => simp only [Fact.map,empty_eval]; exact Holds.t _ spaces
      | el => simp only [Fact.map,h]; exact Holds.t _ decode
      | points =>
        change Holds (.t (ev Universe.base) (.t base points))
        rw [base_eval]; constructor
      | inclusion =>
        change Holds (.m (ev Universe.base)
          (run .pull [ev Universe.base,ev Raw.empty,run .terminal [ev Universe.base],
            .t empty ordinary]) (.m base _ inclusion))
        rw [base_eval,empty_eval,run_terminal,run_pull]
        exact Holds.m base _ inclusion

theorem reading : Reading (inputs f m) Directed.generic pairCtx :=
  ⟨model f m,codes f m,rfl,ends f m,ctx_eval f m⟩

theorem arg_eval : ev Universe.argument = .m pairCtx atPoint arg := by
  change run .var [ev Universe.base,.t base points] = _
  rw [base_eval,run_var]

theorem body_eval : ev (Universe.body op) = .m pairCtx atPoint (twice f) := by
  change run .app [ev Universe.base,.t base points,ev Universe.fiber,
    run .app [ev Raw.empty,.t empty spaces,ev arrows,.m empty poly f]] = _
  rw [base_eval,fiber_eval,empty_eval,arrows_eval,run_app,run_app]
  rfl

theorem pointwise_eval : ev (Universe.identity op) = .t empty (CodesModel.pointwise f) := by
  change run .pi [ev Raw.empty,.t empty spaces,run .pi [ev Universe.base,.t base points,
    run .path [ev Universe.ctx,ev Universe.fiber,ev (Universe.body op),ev Universe.argument]]] = _
  rw [empty_eval,base_eval,ctx_eval,fiber_eval,body_eval,arg_eval,run_path,run_pi,run_pi]; rfl

theorem equality_eval : ev Directed.conclusion = .t empty (TypeOver.identity poly f identityOp) := by
  change run .path [ev Raw.empty,ev family,.m empty poly f,run .lam [ev Raw.empty,.t empty spaces,
    ev arrows,run .lam [ev Universe.base,.t base points,ev Universe.fiber,ev Universe.argument]]] = _
  rw [empty_eval,poly_eval,arrows_eval,base_eval,fiber_eval,arg_eval,run_lam,run_lam,run_path]; rfl

theorem pointwise : Nonempty (CodesModel.pointwise f).Value :=
  Reading.section_of (empty_eval f (fun _ => .bad)) (pointwise_eval f _)
    ((reading f _).transfer Directed.pointwise)

theorem equality : Nonempty (TypeOver.identity poly f identityOp).Value :=
  Reading.section_of (empty_eval f (fun _ => .bad)) (equality_eval f _)
    ((reading f _).transfer Directed.equality)

end Internal
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
