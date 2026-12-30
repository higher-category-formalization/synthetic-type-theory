import TriangulatedModel.StrictGraph

open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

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
    run .id [(.c G)] = (.s G G (𝟙 G.obj)) :=
  run_of (.id G)

theorem run_terminal (G : World.{u}) :
    run .terminal [(.c G)] = (.s G (World.empty) (terminal.from G.obj)) :=
  run_of (.terminal G)

theorem run_compose (G : World.{u}) (D : World.{u}) (Z : World.{u}) (F : Arr G D) (K : Arr D Z) :
    run .compose [(.c G), (.c D), (.c Z), (.s G D F), (.s D Z K)] = (.s G Z (F ≫ K)) :=
  run_of (.compose G D Z F K)

theorem run_under (G : World.{u}) (D : World.{u}) (F : Arr G D) :
    run .under [(.c G), (.c D), (.s G D F)] = (.s (G.lock) (D.lock) (under (G:=G) (D:=D) F)) :=
  run_of (.under G D F)

theorem run_key (G : World.{u}) :
    run .key [(.c G)] = (.s G (G.lock) (G.unit)) :=
  run_of (.key G)

theorem run_drop (G : World.{u}) (A : Fam G) :
    run .drop [(.c G), (.t G A)] = (.s (G.extend A) G (A.projection)) :=
  run_of (.drop G A)

theorem run_forget (G : World.{u}) (A : Fam (G.lock)) :
    run .forget [(.c G), (.t (G.lock) A)] = (.s (G.scope A) G (pop (G:=G) A)) :=
  run_of (.forget G A)

theorem run_pull (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
    run .pull [(.c G), (.c D), (.s G D F), (.t D A)] = (.t G (A.pull F)) :=
  run_of (.pull G D F A)

theorem run_term (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
    run .term [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] = (.m G (A.pull F) (substitute X F)) :=
  run_of (.term G D F A X)

theorem run_var (G : World.{u}) (A : Fam G) :
    run .var [(.c G), (.t G A)] = (.m (G.extend A) (A.pull (A.projection)) (A.var)) :=
  run_of (.var G A)

theorem run_fresh (G : World.{u}) (A : Fam (G.lock)) :
    run .fresh [(.c G), (.t (G.lock) A)] = (.m ((G.scope A).lock) (A.pull (under (G:=(G.scope A)) (D:=G) (pop (G:=G) A))) (World.fresh G A)) :=
  run_of (.fresh G A)

theorem run_pair (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val (A.pull F)) :
    run .pair [(.c G), (.c D), (.s G D F), (.t D A), (.m G (A.pull F) X)] = (.s G (D.extend A) (A.pair F X)) :=
  run_of (.pair G D F A X)

theorem run_bind (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) (X : Val (A.pull (under (G:=G) (D:=D) F))) :
    run .bind [(.c G), (.c D), (.s G D F), (.t (D.lock) A), (.m (G.lock) (A.pull (under (G:=G) (D:=D) F)) X)] = (.s G (D.scope A) (World.bind (G:=G) (D:=D) F A X)) :=
  run_of (.bind G D F A X)

theorem run_liftSub (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
    run .liftSub [(.c G), (.c D), (.s G D F), (.t D A)] = (.s (G.extend (A.pull F)) (D.extend A) (A.lift F)) :=
  run_of (.liftSub G D F A)

theorem run_liftAnn (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) :
    run .liftAnn [(.c G), (.c D), (.s G D F), (.t (D.lock) A)] = (.s (G.scope (A.pull (under (G:=G) (D:=D) F))) (D.scope A) (D.lift A F)) :=
  run_of (.liftAnn G D F A)

theorem run_box (G : World.{u}) (A : Fam (G.lock)) :
    run .box [(.c G), (.t (G.lock) A)] = (.t G (G.boxTy A (G.choice A))) :=
  run_of (.box G A)

theorem run_introBox (G : World.{u}) (A : Fam (G.lock)) (X : Val A) :
    run .introBox [(.c G), (.t (G.lock) A), (.m (G.lock) A X)] = (.m G (G.boxTy A (G.choice A)) (G.promote A (G.choice A) X)) :=
  run_of (.introBox G A X)

theorem run_includeAt (G : World.{u}) (A : Fam (G.lock)) :
    run .includeAt [(.c G), (.t (G.lock) A)] = (.s (G.scope A) (G.extend (G.boxTy A (G.choice A))) (G.includeAt A (G.choice A))) :=
  run_of (.includeAt G A)

theorem run_recBox (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.extend (G.boxTy A (G.choice A)))) (V : Val (C.pull (G.includeAt A (G.choice A)))) :
    run .recBox [(.c G), (.t (G.lock) A), (.t (G.extend (G.boxTy A (G.choice A))) C), (.m (G.scope A) (C.pull (G.includeAt A (G.choice A))) V)] = (.m (G.extend (G.boxTy A (G.choice A))) C (G.recBox A (G.choice A) C V)) :=
  run_of (.recBox G A C V)

theorem run_includeLocked (G : World.{u}) (A : Fam (G.lock)) :
    run .includeLocked [(.c G), (.t (G.lock) A)] = (.s (G.scope A) (G.scope ((G.lock).boxTy A (G.choice A))) (G.includeLocked A (G.choice A))) :=
  run_of (.includeLocked G A)

theorem run_recLocked (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope ((G.lock).boxTy A (G.choice A)))) (V : Val (C.pull (G.includeLocked A (G.choice A)))) :
    run .recLocked [(.c G), (.t (G.lock) A), (.t (G.scope ((G.lock).boxTy A (G.choice A))) C), (.m (G.scope A) (C.pull (G.includeLocked A (G.choice A))) V)] = (.m (G.scope ((G.lock).boxTy A (G.choice A))) C (G.recLocked A (G.choice A) C V)) :=
  run_of (.recLocked G A C V)

theorem run_pi (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
    run .pi [(.c G), (.t G A), (.t (G.extend A) C)] = (.t G (A.pi C)) :=
  run_of (.pi G A C)

theorem run_lam (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val C) :
    run .lam [(.c G), (.t G A), (.t (G.extend A) C), (.m (G.extend A) C V)] = (.m G (A.pi C) (A.lam C V)) :=
  run_of (.lam G A C V)

theorem run_app (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val (A.pi C)) :
    run .app [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.pi C) V)] = (.m (G.extend A) C (A.body C V)) :=
  run_of (.app G A C V)

theorem run_modalPi (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) :
    run .modalPi [(.c G), (.t (G.lock) A), (.t (G.scope A) C)] = (.t G (G.product A C)) :=
  run_of (.modalPi G A C)

theorem run_modalLam (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val C) :
    run .modalLam [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m (G.scope A) C V)] = (.m G (G.product A C) (G.abstraction A C V)) :=
  run_of (.modalLam G A C V)

theorem run_modalOpen (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val (G.product A C)) :
    run .modalOpen [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m G (G.product A C) V)] = (.m (G.scope A) C (G.body A C V)) :=
  run_of (.modalOpen G A C V)

theorem run_one (G : World.{u}) :
    run .one [(.c G)] = (.t G (Scope.unitType G.obj)) :=
  run_of (.one G)

theorem run_star (G : World.{u}) :
    run .star [(.c G)] = (.m G (Scope.unitType G.obj) (Scope.unitTerm G.obj)) :=
  run_of (.star G)

theorem run_sigma (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
    run .sigma [(.c G), (.t G A), (.t (G.extend A) C)] = (.t G (A.sigma C)) :=
  run_of (.sigma G A C)

theorem run_graph (G : World.{u}) (A : Fam G) (X : Val A) :
    run .graph [(.c G), (.t G A), (.m G A X)] = (.s G (G.extend A) (A.graph X)) :=
  run_of (.graph G A X)

theorem run_pack (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (X : Val A) (Y : Val (C.pull (A.graph X))) :
    run .pack [(.c G), (.t G A), (.t (G.extend A) C), (.m G A X), (.m G (C.pull (A.graph X)) Y)] = (.m G (A.sigma C) (A.pack C X Y)) :=
  run_of (.pack G A C X Y)

theorem run_fst (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (A.sigma C)) :
    run .fst [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.sigma C) Z)] = (.m G A (A.first C Z)) :=
  run_of (.fst G A C Z)

theorem run_snd (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (A.sigma C)) :
    run .snd [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.sigma C) Z)] = (.m G (C.pull (A.graph (A.first C Z))) (A.second C Z)) :=
  run_of (.snd G A C Z)

theorem run_path (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) :
    run .path [(.c G), (.t G A), (.m G A X), (.m G A Y)] = (.t G (A.identity X Y)) :=
  run_of (.path G A X Y)

theorem run_reflAt (G : World.{u}) (A : Fam G) (X : Val A) :
    run .reflAt [(.c G), (.t G A), (.m G A X)] = (.m G (A.identity X X) (A.refl X)) :=
  run_of (.reflAt G A X)

theorem run_based (G : World.{u}) (A : Fam G) (X : Val A) :
    run .based [(.c G), (.t G A), (.m G A X)] = (.c (G.based A X)) :=
  run_of (.based G A X)

theorem run_center (G : World.{u}) (A : Fam G) (X : Val A) :
    run .center [(.c G), (.t G A), (.m G A X)] = (.s G (G.based A X) (A.atRefl X)) :=
  run_of (.center G A X)

theorem run_endPath (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) (P : Val (A.identity X Y)) :
    run .endPath [(.c G), (.t G A), (.m G A X), (.m G A Y), (.m G (A.identity X Y) P)] = (.s G (G.based A X) (A.double X Y P)) :=
  run_of (.endPath G A X Y P)

theorem run_indPath (G : World.{u}) (A : Fam G) (X : Val A) (C : Fam (G.based A X)) (V : Val (C.pull (A.atRefl X))) :
    run .indPath [(.c G), (.t G A), (.m G A X), (.t (G.based A X) C), (.m G (C.pull (A.atRefl X)) V)] = (.m (G.based A X) C (A.basedJ X C V)) :=
  run_of (.indPath G A X C V)

theorem run_shiftPath (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
    run .shiftPath [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] = (.s (G.based (A.pull F) (substitute X F)) (D.based A X) (A.basedLift X F)) :=
  run_of (.shiftPath G D F A X)

def eval (ρ : Nat → Value.{u}) : ModalSTT.Raw → Value.{u} := Raw.fold ρ run


end World
end StrictFlat
end Context
end RSTT.Triangulated
