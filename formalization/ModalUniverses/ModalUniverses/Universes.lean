import ModalUniverses.Tarski
import ModalSTT.Counit

/-! A universe at level u classifies displays with u-small presentations.
Both code types live one level up. El is implemented by context substitution. -/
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

open RSTT.ModalSTT RSTT.Simplicial.UniverseExtension
open RSTT.Simplicial.Families.Universe
namespace CodesModel

def closed (X : Double.{u}) (h : IsReedyFibrant (Reedy.obj X)) : Fam empty :=
  ⟨⟨_,_,terminalMap X,
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr h⟩,terminalMap _⟩

def ordinary : Fam empty.{u+1} := closed Codes.U.{u} fibrant_codes
def spaces : Fam empty.{u+1} := closed Spaces.{u} DirectedUniverse.fibrant

abbrev types := empty.extend ordinary.{u}
abbrev base := empty.extend spaces.{u}

def decode : Fam types.{u} := Codes.el (top ordinary).map
def space (G : World.{u+1}) (a : Hom G.obj Spaces.{u}) : Fam G :=
  ⟨⟨_,_,pointed,generic_left.1⟩,a⟩

def points : Fam base.{u} := space base (top spaces).map

def inclusion : Val (ordinary.{u}.pull (terminalMap base.obj)) :=
  ⟨DirectedUniverse.embed.comp (top spaces).map,rfl⟩

def environment : Nat → Value.{u+1}
| 0 => .t empty ordinary
| 1 => .t empty spaces
| 2 => .t types decode
| 3 => .t base points
| 4 => .m base _ inclusion
| _ => .bad

open RSTT.ModalSTT.Universe

theorem ev_empty : eval environment.{u} Raw.empty = .c empty := run_empty
theorem ev_S : eval environment.{u} S = .t empty spaces := rfl
theorem ev_U : eval environment.{u} RSTT.ModalSTT.Universe.U = .t empty ordinary := rfl

theorem ev_base : eval environment.{u} RSTT.ModalSTT.Universe.base = .c base := by
  change run .ext [eval environment.{u} Raw.empty, eval environment.{u} S] = _
  rw [ev_empty,ev_S]
  exact run_ext _ _

theorem ev_types : eval environment.{u} (.ext .empty RSTT.ModalSTT.Universe.U) = .c types := by
  change run .ext [eval environment.{u} Raw.empty, eval environment.{u} RSTT.ModalSTT.Universe.U] = _
  rw [ev_empty,ev_U]
  exact run_ext _ _

theorem models : Models RSTT.ModalSTT.Universe.Signature environment.{u} := by
  intro j hj
  cases hj with
  | u => simp only [Fact.map, ev_empty, ev_U]; constructor
  | s => simp only [Fact.map, ev_empty, ev_S]; constructor
  | el => simp only [Fact.map, ev_types]; exact Holds.t types decode
  | points =>
    simp only [Fact.map]
    erw [ev_base]
    exact Holds.t base points
  | inclusion =>
    let b := RSTT.ModalSTT.Universe.base
    change Holds (.m (eval environment.{u} b)
      (run .pull [eval environment b,eval environment Raw.empty,
        run .terminal [eval environment b],eval environment RSTT.ModalSTT.Universe.U])
      (.m base _ inclusion))
    unfold b
    rw [ev_base, ev_empty, ev_U, run_terminal, run_pull]
    exact Holds.m base _ inclusion

theorem every {j} (d : Derives RSTT.ModalSTT.Universe.Signature j) :
    Holds (j.map (eval environment.{u})) := sound models d

variable (G : World.{u+1})

def nameU (a : Hom G.obj Codes.U.{u}) : Val (ordinary.pull (terminalMap G.obj)) :=
  ⟨a,rfl⟩
def nameS (a : Hom G.obj Spaces.{u}) : Val (spaces.pull (terminalMap G.obj)) :=
  ⟨a,rfl⟩

theorem decodeU (a : Hom G.obj Codes.U.{u}) :
    decode.pull (pairSub (G:=G) (D:=empty) (terminalMap G.obj) ordinary (nameU G a)) =
      Codes.el a := rfl

theorem decodeS (a : Hom G.obj Spaces.{u}) :
    points.pull (pairSub (G:=G) (D:=empty) (terminalMap G.obj) spaces (nameS G a)) =
      space G a := rfl

theorem forget_code (a : Hom G.obj Spaces.{u}) :
    inclusion.pull (pairSub (G:=G) (D:=empty) (terminalMap G.obj) spaces (nameS G a)) =
      nameU G (DirectedUniverse.embed.comp a) := rfl

variable {Y : Double.{u+1}}
theorem classifiesU (p : Hom Y G.obj) :
    Nonempty (Classification p Codes.d.{u}) ↔ Nonempty (Presentation.{u} p) ∧ Fib p :=
  (horns.classified p).trans (and_congr_right fun _ => (horns_iff _).trans (hornTest _))

theorem classifiesS (p : Hom Y G.obj) :
    Nonempty (Classification p pointed.{u}) ↔ Nonempty (Presentation.{u} p) ∧
      IsReedyLeftFibration (map p) :=
  classified p

theorem factor (a : Hom G.obj Codes.U.{u}) :
    IsReedyLeftFibration (map (Codes.el a).projection) ↔
      ∃! b : Hom G.obj Spaces.{u}, DirectedUniverse.embed.comp b = a := by
  let i := RSTT.Simplicial.Families.Universe.pullback generic (horns.inclusion.comp a)
  let k := (i.factor horns.inclusion a rfl).factor a (Hom.id _) rfl
  rw [← test_iff]
  constructor
  · intro h
    obtain ⟨b,k⟩ := (factors a).mp (tests.pull k h)
    exact ⟨b,k,fun _ l => DirectedUniverse.cancel (l.trans k.symm)⟩
  · rintro ⟨b,k,_⟩
    have t := (factors a).mpr ⟨b,k⟩
    intro j
    apply (lifts_iff _ _).mpr
    intro f
    exact (((i.factor horns.inclusion a rfl).factor a (Hom.id _) rfl).extendsOver f _).mp
      ((lifts_iff _ _).mp (t j) f)

end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved

/-! Decode at arbitrary arguments and compare the endpoint-indexed
directed equivalence predicate using the paths actually used for J. -/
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

open RSTT.ModalSTT RSTT.Simplicial.UniverseExtension
open RSTT.Simplicial.Families.Universe

namespace CodesModel
variable (G : World.{u+1}) {g x : Raw} {ρ : Nat → Value.{u+1}}

/-- Additional slots can be used for arbitrary parameters. -/
structure InterpretsCodes (ρ : Nat → Value.{u+1}) : Prop where
  utype : eval ρ Universe.U = .t empty ordinary
  stype : eval ρ Universe.S = .t empty spaces
  el : eval ρ Universe.El = .t types decode
  pts : eval ρ Universe.Points = .t base points
  arrow : eval ρ Universe.embed = .m base _ inclusion

theorem initial : InterpretsCodes environment.{u} := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem atU (h : InterpretsCodes ρ) (hg : eval ρ g = .c G)
    (a : Hom G.obj Codes.U.{u})
    (hx : eval ρ x = .m G _ (nameU G a)) :
    eval ρ (Raw.decode g Universe.U Universe.El x) = .t G (Codes.el a) := by
  change run .pull [eval ρ g,run .ext [run .empty [],eval ρ Universe.U],
    run .pair [eval ρ g,run .empty [],run .terminal [eval ρ g],eval ρ Universe.U,eval ρ x],
    eval ρ Universe.El] = _
  rw [hg,hx,h.utype,h.el,run_empty,run_terminal,run_ext,run_pair,run_pull]; rfl

theorem atS (h : InterpretsCodes ρ) (hg : eval ρ g = .c G)
    (a : Hom G.obj Spaces.{u}) (hx : eval ρ x = .m G _ (nameS G a)) :
    eval ρ (Raw.decode g Universe.S Universe.Points x) = .t G (space G a) := by
  change run .pull [eval ρ g,run .ext [run .empty [],eval ρ Universe.S],
    run .pair [eval ρ g,run .empty [],run .terminal [eval ρ g],eval ρ Universe.S,eval ρ x],
    eval ρ Universe.Points] = _
  rw [hg,hx,h.stype,h.pts,run_empty,run_terminal,run_ext,run_pair,run_pull]; rfl

theorem atInclusion (h : InterpretsCodes ρ) (hg : eval ρ g = .c G)
    (a : Hom G.obj Spaces.{u}) (hx : eval ρ x = .m G _ (nameS G a)) :
    eval ρ (Universe.change g x) = .m G _ (nameU G (DirectedUniverse.embed.comp a)) := by
  let b := run .ext [run .empty [],eval ρ Universe.S]
  change run .term [eval ρ g,b,
    run .pair [eval ρ g,run .empty [],run .terminal [eval ρ g],eval ρ Universe.S,eval ρ x],
    run .pull [b,run .empty [],run .terminal [b],eval ρ Universe.U],eval ρ Universe.embed] = _
  unfold b
  rw [hg,hx,h.stype,h.utype,h.arrow,run_empty,run_ext,run_terminal,run_terminal,
    run_pull,run_pair,run_term]; rfl

/-- The comparison on decoded terms has inverse maps natural under substitution. -/
def decodeTerm (a : Hom G.obj Spaces.{u}) :
    Val (space G a) ≃ Val (Codes.el (DirectedUniverse.embed.comp a)) where
  toFun := inclusionSquare.encode
  invFun := inclusionSquare.decode
  left_inv := inclusionSquare.beta
  right_inv := inclusionSquare.eta

theorem decodeTerm_pull (a : Hom G.obj Spaces.{u}) (x : Val (space G a))
    {D : World.{u+1}} (f : Arr D G) :
    decodeTerm D (a.comp f) (x.pull f) = (decodeTerm G a x).pull f :=
  inclusionSquare.encode_pull x f

open Split.Parameter
abbrev pairs := live (prod Spaces.{u} Spaces.{u})
def edges : Fam pairs.{u} := ⟨⟨_,_,Action.endpoints,Action.arrow_fib⟩,.id _⟩
def functions : Fam pairs.{u} := ⟨⟨_,_,Maps.endpoints,Maps.endpoints_fib⟩,Action.codes⟩
def actOnPoints : Field edges.{u} functions := Action.term
def directed : Fam pairs.{u} := equivalent edges functions actOnPoints

theorem directed_iff :
    Nonempty directed.{u}.Value ↔ Levelwise Action.comparison.{u} := by
  let D : Display admissible.{u+1} :=
    ⟨_,_,sum edges.d.p (paths functions.d).q,
      sum_fib edges.d.ok (paths_valid functions.d).endpoints⟩
  have h := Fibers.equiv_iff (p := edges.d.p) (q := functions.d.p)
    (a := edges.name) (b := functions.name) actOnPoints.{u}
    edges.d.ok (paths_valid functions.d) (paths_valid D)
  exact h.trans (weak_size.{u+1,0} Action.square).symm

theorem directed_univalence : Nonempty directed.{u}.Value :=
  directed_iff.mpr Inverse.directed_univalence

theorem directed_at (a b : Hom G.obj Spaces.{u}) :
    Nonempty (directed.pull (pair a b)).Value :=
  directed_univalence.elim fun v => ⟨v.pull (pair a b)⟩

end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
