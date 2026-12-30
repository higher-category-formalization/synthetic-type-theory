import ModalSTT.Syntax
import ModalSTT.Operations

/-! The partial algebra is single valued, including at dependent sorts.
The dummy value is used only to totalize evaluation outside the fragment. -/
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
open RSTT.ModalSTT

inductive Value where
| bad
| c (G : World.{u})
| s (G D : World.{u}) (f : Arr G D)
| t (G : World.{u}) (A : Fam G)
| m (G : World.{u}) (A : Fam G) (X : Val A)

inductive Holds : Fact Value.{u} → Prop where
| c (G : World.{u}) : Holds (.c (.c G))
| s (G D : World.{u}) (f : Arr G D) : Holds (.s (.c G) (.c D) (.s G D f))
| t (G : World.{u}) (A : Fam G) : Holds (.t (.c G) (.t G A))
| m (G : World.{u}) (A : Fam G) (X : Val A) : Holds (.m (.c G) (.t G A) (.m G A X))
| eq (v) : Holds (.eq v v)

inductive Graph : Op → List Value.{u} → Value.{u} → Prop where
| empty  :
      Graph .empty [] (.c (World.empty))
| lock (G : World.{u}) :
      Graph .lock [(.c G)] (.c (G.lock))
| ext (G : World.{u}) (A : Fam G) :
      Graph .ext [(.c G), (.t G A)] (.c (G.extend A))
| ann (G : World.{u}) (A : Fam (G.lock)) :
      Graph .ann [(.c G), (.t (G.lock) A)] (.c (G.scope A))
| id (G : World.{u}) :
      Graph .id [(.c G)] (.s G G (Hom.id G.obj))
| terminal (G : World.{u}) :
      Graph .terminal [(.c G)] (.s G (World.empty) (terminalMap G.obj))
| compose (G : World.{u}) (D : World.{u}) (Z : World.{u}) (F : Arr G D) (K : Arr D Z) :
      Graph .compose [(.c G), (.c D), (.c Z), (.s G D F), (.s D Z K)] (.s G Z (K.comp F))
| under (G : World.{u}) (D : World.{u}) (F : Arr G D) :
      Graph .under [(.c G), (.c D), (.s G D F)] (.s (G.lock) (D.lock) (freeze (G:=G) (D:=D) F))
| key (G : World.{u}) :
      Graph .key [(.c G)] (.s G (G.lock) (G.unit))
| drop (G : World.{u}) (A : Fam G) :
      Graph .drop [(.c G), (.t G A)] (.s (G.extend A) G (proj (G:=G) A))
| forget (G : World.{u}) (A : Fam (G.lock)) :
      Graph .forget [(.c G), (.t (G.lock) A)] (.s (G.scope A) G (pop (G:=G) A))
| pull (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
      Graph .pull [(.c G), (.c D), (.s G D F), (.t D A)] (.t G (A.pull F))
| term (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
      Graph .term [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] (.m G (A.pull F) (X.pull F))
| var (G : World.{u}) (A : Fam G) :
      Graph .var [(.c G), (.t G A)] (.m (G.extend A) (A.pull (proj (G:=G) A)) (top (G:=G) A))
| fresh (G : World.{u}) (A : Fam (G.lock)) :
      Graph .fresh [(.c G), (.t (G.lock) A)] (.m ((G.scope A).lock) (A.pull (freeze (G:=(G.scope A)) (D:=G) (pop (G:=G) A))) (World.fresh G A))
| pair (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val (A.pull F)) :
      Graph .pair [(.c G), (.c D), (.s G D F), (.t D A), (.m G (A.pull F) X)] (.s G (D.extend A) (pairSub (G:=G) (D:=D) F A X))
| bind (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) (X : Val (A.pull (freeze (G:=G) (D:=D) F))) :
      Graph .bind [(.c G), (.c D), (.s G D F), (.t (D.lock) A), (.m (G.lock) (A.pull (freeze (G:=G) (D:=D) F)) X)] (.s G (D.scope A) (World.bind (G:=G) (D:=D) F A X))
| liftSub (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
      Graph .liftSub [(.c G), (.c D), (.s G D F), (.t D A)] (.s (G.extend (A.pull F)) (D.extend A) (raise (G:=G) (D:=D) F A))
| liftAnn (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) :
      Graph .liftAnn [(.c G), (.c D), (.s G D F), (.t (D.lock) A)] (.s (G.scope (A.pull (freeze (G:=G) (D:=D) F))) (D.scope A) (raiseLocked (G:=G) (D:=D) F A))
| box (G : World.{u}) (A : Fam (G.lock)) :
      Graph .box [(.c G), (.t (G.lock) A)] (.t G (G.boxTy A))
| introBox (G : World.{u}) (A : Fam (G.lock)) (X : Val A) :
      Graph .introBox [(.c G), (.t (G.lock) A), (.m (G.lock) A X)] (.m G (G.boxTy A) (G.promote A X))
| includeAt (G : World.{u}) (A : Fam (G.lock)) :
      Graph .includeAt [(.c G), (.t (G.lock) A)] (.s (G.scope A) (G.extend (G.boxTy A)) (G.includeAt A))
| recBox (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.extend (G.boxTy A))) (V : Val (C.pull (G.includeAt A))) :
      Graph .recBox [(.c G), (.t (G.lock) A), (.t (G.extend (G.boxTy A)) C), (.m (G.scope A) (C.pull (G.includeAt A)) V)] (.m (G.extend (G.boxTy A)) C (G.recBox A C V))
| includeLocked (G : World.{u}) (A : Fam (G.lock)) :
      Graph .includeLocked [(.c G), (.t (G.lock) A)] (.s (G.scope A) (G.scope ((G.lock).boxTy A)) (G.includeLocked A))
| recLocked (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope ((G.lock).boxTy A))) (V : Val (C.pull (G.includeLocked A))) :
      Graph .recLocked [(.c G), (.t (G.lock) A), (.t (G.scope ((G.lock).boxTy A)) C), (.m (G.scope A) (C.pull (G.includeLocked A)) V)] (.m (G.scope ((G.lock).boxTy A)) C (G.recLocked A C V))
| pi (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
      Graph .pi [(.c G), (.t G A), (.t (G.extend A) C)] (.t G (TypeOver.pi A C))
| lam (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val C) :
      Graph .lam [(.c G), (.t G A), (.t (G.extend A) C), (.m (G.extend A) C V)] (.m G (TypeOver.pi A C) (Split.lam V))
| app (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val (TypeOver.pi A C)) :
      Graph .app [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.pi A C) V)] (.m (G.extend A) C (applyAt C.name V))
| modalPi (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) :
      Graph .modalPi [(.c G), (.t (G.lock) A), (.t (G.scope A) C)] (.t G (G.product A C))
| modalLam (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val C) :
      Graph .modalLam [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m (G.scope A) C V)] (.m G (G.product A C) (Split.lam V))
| modalOpen (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val (G.product A C)) :
      Graph .modalOpen [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m G (G.product A C) V)] (.m (G.scope A) C (applyAt C.name V))
| one (G : World.{u}) :
      Graph .one [(.c G)] (.t G (TypeOver.unit G.obj))
| star (G : World.{u}) :
      Graph .star [(.c G)] (.m G (TypeOver.unit G.obj) (TypeOver.star G.obj))
| sigma (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
      Graph .sigma [(.c G), (.t G A), (.t (G.extend A) C)] (.t G (TypeOver.sigma A C))
| graph (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .graph [(.c G), (.t G A), (.m G A X)] (.s G (G.extend A) (Split.graph X))
| pack (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (X : Val A) (Y : Val (C.pull (Split.graph X))) :
      Graph .pack [(.c G), (.t G A), (.t (G.extend A) C), (.m G A X), (.m G (C.pull (Split.graph X)) Y)] (.m G (TypeOver.sigma A C) (Split.tuple X Y))
| fst (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (TypeOver.sigma A C)) :
      Graph .fst [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.sigma A C) Z)] (.m G A (Split.first Z))
| snd (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (TypeOver.sigma A C)) :
      Graph .snd [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.sigma A C) Z)] (.m G (C.pull (Split.graph (Split.first Z))) (Split.second Z))
| path (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) :
      Graph .path [(.c G), (.t G A), (.m G A X), (.m G A Y)] (.t G (TypeOver.identity A X Y))
| reflAt (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .reflAt [(.c G), (.t G A), (.m G A X)] (.m G (TypeOver.identity A X X) (G.reflexivity A X))
| based (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .based [(.c G), (.t G A), (.m G A X)] (.c (G.based A X))
| center (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .center [(.c G), (.t G A), (.m G A X)] (.s G (G.based A X) (G.center A X))
| endPath (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) (P : Val (TypeOver.identity A X Y)) :
      Graph .endPath [(.c G), (.t G A), (.m G A X), (.m G A Y), (.m G (TypeOver.identity A X Y) P)] (.s G (G.based A X) (G.toBased A X Y P))
| indPath (G : World.{u}) (A : Fam G) (X : Val A) (C : Fam (G.based A X)) (V : Val (C.pull (G.center A X))) :
      Graph .indPath [(.c G), (.t G A), (.m G A X), (.t (G.based A X) C), (.m G (C.pull (G.center A X)) V)] (.m (G.based A X) C (G.pathInd A X C V))
| shiftPath (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
      Graph .shiftPath [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] (.s (G.based (A.pull F) (X.pull F)) (D.based A X) (D.shiftPath A X F))

theorem Graph.unique {o xs v w} (h : Graph.{u} o xs v) (k : Graph o xs w) : v = w := by
  cases h <;> cases k <;> rfl

open Classical in
def run (o : Op) (xs : List Value.{u}) : Value.{u} :=
  if h : ∃ v, Graph o xs v then h.choose else .bad


theorem run_of {o xs v} (h : Graph.{u} o xs v) : run o xs = v := by
  unfold run
  rw [dite_eq_left (show ∃ x, Graph o xs x from ⟨_,h⟩)]
  exact Graph.unique (Exists.choose_spec _) h

theorem run_empty  :
    run .empty [] = (.c (World.empty)) :=
  run_of (.empty)

theorem run_lock (G : World.{u}) :
    run .lock [(.c G)] = (.c (G.lock)) :=
  run_of (.lock G)

theorem run_ext (G : World.{u}) (A : Fam G) :
    run .ext [(.c G), (.t G A)] = (.c (G.extend A)) :=
  run_of (.ext G A)

theorem run_ann (G : World.{u}) (A : Fam (G.lock)) :
    run .ann [(.c G), (.t (G.lock) A)] = (.c (G.scope A)) :=
  run_of (.ann G A)

theorem run_id (G : World.{u}) :
    run .id [(.c G)] = (.s G G (Hom.id G.obj)) :=
  run_of (.id G)

theorem run_terminal (G : World.{u}) :
    run .terminal [(.c G)] = (.s G (World.empty) (terminalMap G.obj)) :=
  run_of (.terminal G)

theorem run_compose (G : World.{u}) (D : World.{u}) (Z : World.{u}) (F : Arr G D) (K : Arr D Z) :
    run .compose [(.c G), (.c D), (.c Z), (.s G D F), (.s D Z K)] = (.s G Z (K.comp F)) :=
  run_of (.compose G D Z F K)

theorem run_under (G : World.{u}) (D : World.{u}) (F : Arr G D) :
    run .under [(.c G), (.c D), (.s G D F)] = (.s (G.lock) (D.lock) (freeze (G:=G) (D:=D) F)) :=
  run_of (.under G D F)

theorem run_key (G : World.{u}) :
    run .key [(.c G)] = (.s G (G.lock) (G.unit)) :=
  run_of (.key G)

theorem run_drop (G : World.{u}) (A : Fam G) :
    run .drop [(.c G), (.t G A)] = (.s (G.extend A) G (proj (G:=G) A)) :=
  run_of (.drop G A)

theorem run_forget (G : World.{u}) (A : Fam (G.lock)) :
    run .forget [(.c G), (.t (G.lock) A)] = (.s (G.scope A) G (pop (G:=G) A)) :=
  run_of (.forget G A)

theorem run_pull (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
    run .pull [(.c G), (.c D), (.s G D F), (.t D A)] = (.t G (A.pull F)) :=
  run_of (.pull G D F A)

theorem run_term (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
    run .term [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] = (.m G (A.pull F) (X.pull F)) :=
  run_of (.term G D F A X)

theorem run_var (G : World.{u}) (A : Fam G) :
    run .var [(.c G), (.t G A)] = (.m (G.extend A) (A.pull (proj (G:=G) A)) (top (G:=G) A)) :=
  run_of (.var G A)

theorem run_fresh (G : World.{u}) (A : Fam (G.lock)) :
    run .fresh [(.c G), (.t (G.lock) A)] = (.m ((G.scope A).lock) (A.pull (freeze (G:=(G.scope A)) (D:=G) (pop (G:=G) A))) (World.fresh G A)) :=
  run_of (.fresh G A)

theorem run_pair (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val (A.pull F)) :
    run .pair [(.c G), (.c D), (.s G D F), (.t D A), (.m G (A.pull F) X)] = (.s G (D.extend A) (pairSub (G:=G) (D:=D) F A X)) :=
  run_of (.pair G D F A X)

theorem run_bind (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) (X : Val (A.pull (freeze (G:=G) (D:=D) F))) :
    run .bind [(.c G), (.c D), (.s G D F), (.t (D.lock) A), (.m (G.lock) (A.pull (freeze (G:=G) (D:=D) F)) X)] = (.s G (D.scope A) (World.bind (G:=G) (D:=D) F A X)) :=
  run_of (.bind G D F A X)

theorem run_liftSub (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
    run .liftSub [(.c G), (.c D), (.s G D F), (.t D A)] = (.s (G.extend (A.pull F)) (D.extend A) (raise (G:=G) (D:=D) F A)) :=
  run_of (.liftSub G D F A)

theorem run_liftAnn (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) :
    run .liftAnn [(.c G), (.c D), (.s G D F), (.t (D.lock) A)] = (.s (G.scope (A.pull (freeze (G:=G) (D:=D) F))) (D.scope A) (raiseLocked (G:=G) (D:=D) F A)) :=
  run_of (.liftAnn G D F A)

theorem run_box (G : World.{u}) (A : Fam (G.lock)) :
    run .box [(.c G), (.t (G.lock) A)] = (.t G (G.boxTy A)) :=
  run_of (.box G A)

theorem run_introBox (G : World.{u}) (A : Fam (G.lock)) (X : Val A) :
    run .introBox [(.c G), (.t (G.lock) A), (.m (G.lock) A X)] = (.m G (G.boxTy A) (G.promote A X)) :=
  run_of (.introBox G A X)

theorem run_includeAt (G : World.{u}) (A : Fam (G.lock)) :
    run .includeAt [(.c G), (.t (G.lock) A)] = (.s (G.scope A) (G.extend (G.boxTy A)) (G.includeAt A)) :=
  run_of (.includeAt G A)

theorem run_recBox (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.extend (G.boxTy A))) (V : Val (C.pull (G.includeAt A))) :
    run .recBox [(.c G), (.t (G.lock) A), (.t (G.extend (G.boxTy A)) C), (.m (G.scope A) (C.pull (G.includeAt A)) V)] = (.m (G.extend (G.boxTy A)) C (G.recBox A C V)) :=
  run_of (.recBox G A C V)

theorem run_includeLocked (G : World.{u}) (A : Fam (G.lock)) :
    run .includeLocked [(.c G), (.t (G.lock) A)] = (.s (G.scope A) (G.scope ((G.lock).boxTy A)) (G.includeLocked A)) :=
  run_of (.includeLocked G A)

theorem run_recLocked (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope ((G.lock).boxTy A))) (V : Val (C.pull (G.includeLocked A))) :
    run .recLocked [(.c G), (.t (G.lock) A), (.t (G.scope ((G.lock).boxTy A)) C), (.m (G.scope A) (C.pull (G.includeLocked A)) V)] = (.m (G.scope ((G.lock).boxTy A)) C (G.recLocked A C V)) :=
  run_of (.recLocked G A C V)

theorem run_pi (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
    run .pi [(.c G), (.t G A), (.t (G.extend A) C)] = (.t G (TypeOver.pi A C)) :=
  run_of (.pi G A C)

theorem run_lam (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val C) :
    run .lam [(.c G), (.t G A), (.t (G.extend A) C), (.m (G.extend A) C V)] = (.m G (TypeOver.pi A C) (Split.lam V)) :=
  run_of (.lam G A C V)

theorem run_app (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val (TypeOver.pi A C)) :
    run .app [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.pi A C) V)] = (.m (G.extend A) C (applyAt C.name V)) :=
  run_of (.app G A C V)

theorem run_modalPi (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) :
    run .modalPi [(.c G), (.t (G.lock) A), (.t (G.scope A) C)] = (.t G (G.product A C)) :=
  run_of (.modalPi G A C)

theorem run_modalLam (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val C) :
    run .modalLam [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m (G.scope A) C V)] = (.m G (G.product A C) (Split.lam V)) :=
  run_of (.modalLam G A C V)

theorem run_modalOpen (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val (G.product A C)) :
    run .modalOpen [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m G (G.product A C) V)] = (.m (G.scope A) C (applyAt C.name V)) :=
  run_of (.modalOpen G A C V)

theorem run_one (G : World.{u}) :
    run .one [(.c G)] = (.t G (TypeOver.unit G.obj)) :=
  run_of (.one G)

theorem run_star (G : World.{u}) :
    run .star [(.c G)] = (.m G (TypeOver.unit G.obj) (TypeOver.star G.obj)) :=
  run_of (.star G)

theorem run_sigma (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
    run .sigma [(.c G), (.t G A), (.t (G.extend A) C)] = (.t G (TypeOver.sigma A C)) :=
  run_of (.sigma G A C)

theorem run_graph (G : World.{u}) (A : Fam G) (X : Val A) :
    run .graph [(.c G), (.t G A), (.m G A X)] = (.s G (G.extend A) (Split.graph X)) :=
  run_of (.graph G A X)

theorem run_pack (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (X : Val A) (Y : Val (C.pull (Split.graph X))) :
    run .pack [(.c G), (.t G A), (.t (G.extend A) C), (.m G A X), (.m G (C.pull (Split.graph X)) Y)] = (.m G (TypeOver.sigma A C) (Split.tuple X Y)) :=
  run_of (.pack G A C X Y)

theorem run_fst (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (TypeOver.sigma A C)) :
    run .fst [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.sigma A C) Z)] = (.m G A (Split.first Z)) :=
  run_of (.fst G A C Z)

theorem run_snd (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (TypeOver.sigma A C)) :
    run .snd [(.c G), (.t G A), (.t (G.extend A) C), (.m G (TypeOver.sigma A C) Z)] = (.m G (C.pull (Split.graph (Split.first Z))) (Split.second Z)) :=
  run_of (.snd G A C Z)

theorem run_path (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) :
    run .path [(.c G), (.t G A), (.m G A X), (.m G A Y)] = (.t G (TypeOver.identity A X Y)) :=
  run_of (.path G A X Y)

theorem run_reflAt (G : World.{u}) (A : Fam G) (X : Val A) :
    run .reflAt [(.c G), (.t G A), (.m G A X)] = (.m G (TypeOver.identity A X X) (G.reflexivity A X)) :=
  run_of (.reflAt G A X)

theorem run_based (G : World.{u}) (A : Fam G) (X : Val A) :
    run .based [(.c G), (.t G A), (.m G A X)] = (.c (G.based A X)) :=
  run_of (.based G A X)

theorem run_center (G : World.{u}) (A : Fam G) (X : Val A) :
    run .center [(.c G), (.t G A), (.m G A X)] = (.s G (G.based A X) (G.center A X)) :=
  run_of (.center G A X)

theorem run_endPath (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) (P : Val (TypeOver.identity A X Y)) :
    run .endPath [(.c G), (.t G A), (.m G A X), (.m G A Y), (.m G (TypeOver.identity A X Y) P)] = (.s G (G.based A X) (G.toBased A X Y P)) :=
  run_of (.endPath G A X Y P)

theorem run_indPath (G : World.{u}) (A : Fam G) (X : Val A) (C : Fam (G.based A X)) (V : Val (C.pull (G.center A X))) :
    run .indPath [(.c G), (.t G A), (.m G A X), (.t (G.based A X) C), (.m G (C.pull (G.center A X)) V)] = (.m (G.based A X) C (G.pathInd A X C V)) :=
  run_of (.indPath G A X C V)

theorem run_shiftPath (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
    run .shiftPath [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] = (.s (G.based (A.pull F) (X.pull F)) (D.based A X) (D.shiftPath A X F)) :=
  run_of (.shiftPath G D F A X)

def eval (ρ : Nat → Value.{u}) : Raw → Value.{u} := Raw.fold ρ run

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
