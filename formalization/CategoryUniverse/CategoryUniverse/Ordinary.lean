import CategoryUniverse.Encoding

/-! Use the old universe formation and decoding rules only. The two
parameters are terms of U whose values are constructed in Encoding. -/
namespace RSTT.ModalSTT.OrdinaryCat

def code := Raw.atom 13
def cat := Raw.decode .empty Universe.U Universe.El code
def base := Raw.ext .empty cat
def family := Raw.atom 14
def el := Raw.decode base Universe.U Universe.El family

inductive Theory : ModalTheory where
| prior {j} : Universe.Signature j → Theory j
| name : Theory (.m .empty (.codes .empty Universe.U) code)
| fiber : Theory (.m base (.codes base Universe.U) family)

theorem typed : Derives Theory (.t .empty cat) :=
  .decode .empty (.hyp (.prior .u)) (.hyp (.prior .el)) (.hyp .name)

theorem regular : Regular Theory := by
  intro j h
  cases h with
  | prior d => exact Universe.presupposes (Universe.regular _ d) (fun _ k => .prior k)
  | name => exact Derives.codes .empty (.hyp (.prior .u))
  | fiber => exact Derives.codes (.ext .empty typed) (.hyp (.prior .u))

theorem decoded : Derives Theory (.t base el) :=
  .decode (.ext .empty typed) (.hyp (.prior .u)) (.hyp (.prior .el)) (.hyp .fiber)

theorem apply {g x} (hg : Derives Theory (.c g)) (hx : Derives Theory (.m g (.codes g cat) x)) :
    Derives Theory (.t g (.decode g cat el x)) :=
  .decode hg typed decoded hx

end RSTT.ModalSTT.OrdinaryCat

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
open ModalSTT Simplicial.UniverseExtension
open ModalSTT.OrdinaryCat (cat el code)
namespace Encoding

def inputs : Nat → World.Value.{u+2}
| 13 => .m empty _ (CodesModel.nameU empty name)
| 14 => .m context _ (CodesModel.nameU context family)
| _ => .bad

def env := Language.env inputs.{u}

theorem atCat : World.eval env.{u} cat = .t empty space :=
  CodesModel.atU _ (Language.original inputs) (Language.empty_eq inputs)
    name (x:=code) rfl

theorem atBase : World.eval env.{u} OrdinaryCat.base = .c context := by
  change run .ext [World.eval env.{u} Raw.empty,World.eval env cat] = _
  rw [atCat,show World.eval env.{u} Raw.empty = .c empty from run_empty,run_ext]

theorem atFamily : World.eval env.{u} el = .t context (Codes.el family) :=
  CodesModel.atU _ (Language.original inputs) atBase family (x:=OrdinaryCat.family) rfl

theorem models : Models OrdinaryCat.Theory env.{u} := by
  intro j h
  cases h with
  | prior d => exact Language.models inputs _ (.prior (.prior d))
  | name =>
    change Holds (.m (World.eval env.{u} Raw.empty)
      (run .pull [World.eval env Raw.empty,World.eval env Raw.empty,
        run .terminal [World.eval env Raw.empty],.t empty CodesModel.ordinary])
      (.m empty _ (CodesModel.nameU empty name)))
    rw [show World.eval env.{u} Raw.empty = .c empty from run_empty,run_terminal,run_pull]
    exact Holds.m _ _ _
  | fiber =>
    change Holds (.m (World.eval env.{u} OrdinaryCat.base)
      (run .pull [World.eval env OrdinaryCat.base,World.eval env Raw.empty,
        run .terminal [World.eval env OrdinaryCat.base],.t empty CodesModel.ordinary])
      (.m context _ (CodesModel.nameU context family)))
    rw [atBase,show World.eval env.{u} Raw.empty = .c empty from run_empty,run_terminal,run_pull]
    exact Holds.m _ _ _

theorem every {j} (d : Derives OrdinaryCat.Theory j) :
    Holds (j.map (World.eval env.{u})) := sound models d


/-- Evaluation of ordinary decoding at an actual coded diagram.
No additional type formation declaration is used in this signature. -/
theorem application {G : World.{u+2}} {g x : Raw}
    (hg : World.eval env.{u} g = .c G) (a : Hom G.obj codes.{u})
    (hx : World.eval env.{u} x = .m G (space.pull (terminalMap G.obj)) (encode a)) :
    World.eval env.{u} (Raw.decode g cat el x) = .t G (Codes.el (elements.name.comp a)) := by
  change run .pull [World.eval env g, World.eval env OrdinaryCat.base,
    run .pair [World.eval env g,run .empty [],run .terminal [World.eval env g],
      World.eval env cat,World.eval env x],World.eval env el] = _
  rw [atBase,hg,hx,atCat,atFamily,run_empty,run_terminal,run_pair,run_pull,← beta]
  rfl

end Encoding
end
end RSTT.CategoryUniverse
