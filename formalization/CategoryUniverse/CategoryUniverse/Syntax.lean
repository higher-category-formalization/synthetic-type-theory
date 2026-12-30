import CategoryUniverse.Selection

/-! A Tarski interface to the constructed category family. Neither the
signature nor the evaluator takes a classification or univalence axiom. -/
namespace RSTT.ModalSTT.Categories

def Cat := Raw.atom 11
def El := Raw.atom 12
def base := Raw.ext .empty Cat

inductive Theory : ModalTheory where
| prior {j} : Directed.WithI Universe.Signature j → Theory j
| cat : Theory (.t .empty Cat)
| el : Theory (.t base El)

theorem regular : Regular Theory := by
  intro j h
  cases h with
  | cat => exact Derives.empty
  | el => exact Derives.ext .empty (.hyp Theory.cat)
  | prior p =>
    cases p with
    | prior d => exact Universe.presupposes (Universe.regular _ d) (fun _ k => .prior (.prior k))
    | interval => exact Derives.empty
    | endpt => exact Derives.hyp (.prior .interval)

variable {g h x f : Raw}

theorem decode (hg : Derives Theory (.c g)) (hx : Derives Theory (.m g (.codes g Cat) x)) :
    Derives Theory (.t g (.decode g Cat El x)) :=
  .decode hg (.hyp .cat) (.hyp .el) hx

theorem change (hh : Derives Theory (.c h)) (hg : Derives Theory (.c g))
    (hf : Derives Theory (.s h g f)) (hx : Derives Theory (.m g (.codes g Cat) x)) :
    Derives Theory (.eq (.pull h g f (.decode g Cat El x))
      (.decode h Cat El (.term h g f (.codes g Cat) x))) :=
  .decode_pull hh hg hf (.hyp .cat) (.hyp .el) hx

end RSTT.ModalSTT.Categories

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open ModalSTT
namespace Language

abbrev ctx := empty.extend category.{u}

def family (G : World.{u+1}) (a : Hom G.obj codes.{u}) : Fam G :=
  ⟨⟨_,_,Elements.project,Elements.relative.reedy⟩,a⟩

def generic : Fam ctx.{u} := family _ (top category).map

def env (extra : Nat → World.Value.{u+1}) : Nat → World.Value.{u+1}
| 0 => CodesModel.environment 0
| 1 => CodesModel.environment 1
| 2 => CodesModel.environment 2
| 3 => CodesModel.environment 3
| 4 => CodesModel.environment 4
| 8 => .t empty CodesModel.intervalType
| 9 => .m empty _ (CodesModel.endTerm 0)
| 10 => .m empty _ (CodesModel.endTerm 1)
| 11 => .t empty category
| 12 => .t ctx generic
| i => extra i

variable (r : Nat → World.Value.{u+1})
local notation "ev" => World.eval (env r)

theorem ends (i : Fin 2) :
    ev (Directed.vertex i) = .m empty _ (CodesModel.endTerm i) := by
  fin_cases i <;> rfl

theorem original : CodesModel.InterpretsCodes (env r) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem empty_eq : ev Raw.empty = .c empty := run_empty

theorem models : Models ModalSTT.Categories.Theory (env r) := by
  intro j h
  cases h with
  | cat => simp only [Fact.map,empty_eq]; exact Holds.t _ category
  | el =>
    change Holds (.t (run .ext [ev Raw.empty,.t empty category]) (.t ctx generic))
    rw [empty_eq,run_ext]
    exact Holds.t _ _
  | prior d =>
    cases d with
    | interval => simp only [Fact.map,empty_eq]; exact Holds.t _ CodesModel.intervalType
    | endpt i => simp only [Fact.map,empty_eq,ends]; exact Holds.m _ _ (CodesModel.endTerm i)
    | prior q =>
      cases q with
      | u => exact CodesModel.models _ .u
      | s => exact CodesModel.models _ .s
      | el => exact CodesModel.models _ .el
      | points => exact CodesModel.models _ .points
      | inclusion => exact CodesModel.models _ .inclusion

theorem every {j} (d : Derives ModalSTT.Categories.Theory j) : Holds (j.map ev) :=
  sound (models r) d

variable {g x : Raw} {G : World.{u+1}}

def name (G : World.{u+1}) (a : Hom G.obj codes.{u}) :
    Val (category.pull (terminalMap G.obj)) := ⟨a,rfl⟩

theorem computes (hg : ev g = .c G) (a : Hom G.obj codes.{u})
    (hx : ev x = .m G _ (name G a)) :
    ev (Raw.decode g ModalSTT.Categories.Cat ModalSTT.Categories.El x) =
      .t G (family G a) := by
  change run .pull [ev g,run .ext [run .empty [],.t empty category],
    run .pair [ev g,run .empty [],run .terminal [ev g],.t empty category,ev x],
    .t ctx generic] = _
  rw [hg,hx,run_empty,run_terminal,run_ext,run_pair,run_pull]
  rfl

theorem total {T : Double.{u+1}} (hg : ev g = .c (live T)) (a : Hom T codes.{u})
    (hx : ev x = .m (live T) _ (name _ a)) :
    ev (Raw.decode g ModalSTT.Categories.Cat ModalSTT.Categories.El x) =
      .t (live T) (Elements.decode a) ∧
      (Elements.comparison a).hom ≫
        (Grothendieck.HornLifts.familyOf (Elements.code a)).projection = Elements.drop a :=
  ⟨computes r hg a hx,Elements.over a⟩

end Language
end
end RSTT.CategoryUniverse
