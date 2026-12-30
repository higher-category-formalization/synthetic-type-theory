import ModalSTT.Syntax
import TriangulatedModel.StrictRecLocked
import TriangulatedModel.StrictProduct
import TriangulatedModel.BasedStability
import TriangulatedModel.Pairs
import TriangulatedModel.ModalSyntax

/-!
# Evaluation of the explicit-substitution language in cubical worlds

The graph follows the constructors of ModalSTT.Syntax and the
dependent sort indexing of ModalSTT.Evaluation. The shapes,
fibrations and all displayed types here are the cubical ones.
-/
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

def empty : World.{u} := live (⊤_ Cubes)
abbrev Val {X : Cubes.{u}} (A : Family X) := A.Value

abbrev choice (G : World.{u}) (A : Fam G.lock) : G.Factor A :=
  Modal.factor (read .flat) A.d.p

def based (G : World.{u}) (A : Fam G) (x : A.Value) : World :=
  live (A.dependent x).total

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
      Graph .id [(.c G)] (.s G G (𝟙 G.obj))
| terminal (G : World.{u}) :
      Graph .terminal [(.c G)] (.s G (World.empty) (terminal.from G.obj))
| compose (G : World.{u}) (D : World.{u}) (Z : World.{u}) (F : Arr G D) (K : Arr D Z) :
      Graph .compose [(.c G), (.c D), (.c Z), (.s G D F), (.s D Z K)] (.s G Z (F ≫ K))
| under (G : World.{u}) (D : World.{u}) (F : Arr G D) :
      Graph .under [(.c G), (.c D), (.s G D F)] (.s (G.lock) (D.lock) (under (G:=G) (D:=D) F))
| key (G : World.{u}) :
      Graph .key [(.c G)] (.s G (G.lock) (G.unit))
| drop (G : World.{u}) (A : Fam G) :
      Graph .drop [(.c G), (.t G A)] (.s (G.extend A) G (A.projection))
| forget (G : World.{u}) (A : Fam (G.lock)) :
      Graph .forget [(.c G), (.t (G.lock) A)] (.s (G.scope A) G (pop (G:=G) A))
| pull (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
      Graph .pull [(.c G), (.c D), (.s G D F), (.t D A)] (.t G (A.pull F))
| term (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
      Graph .term [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] (.m G (A.pull F) (substitute X F))
| var (G : World.{u}) (A : Fam G) :
      Graph .var [(.c G), (.t G A)] (.m (G.extend A) (A.pull (A.projection)) (A.var))
| fresh (G : World.{u}) (A : Fam (G.lock)) :
      Graph .fresh [(.c G), (.t (G.lock) A)] (.m ((G.scope A).lock) (A.pull (under (G:=(G.scope A)) (D:=G) (pop (G:=G) A))) (World.fresh G A))
| pair (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val (A.pull F)) :
      Graph .pair [(.c G), (.c D), (.s G D F), (.t D A), (.m G (A.pull F) X)] (.s G (D.extend A) (A.pair F X))
| bind (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) (X : Val (A.pull (under (G:=G) (D:=D) F))) :
      Graph .bind [(.c G), (.c D), (.s G D F), (.t (D.lock) A), (.m (G.lock) (A.pull (under (G:=G) (D:=D) F)) X)] (.s G (D.scope A) (World.bind (G:=G) (D:=D) F A X))
| liftSub (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) :
      Graph .liftSub [(.c G), (.c D), (.s G D F), (.t D A)] (.s (G.extend (A.pull F)) (D.extend A) (A.lift F))
| liftAnn (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam (D.lock)) :
      Graph .liftAnn [(.c G), (.c D), (.s G D F), (.t (D.lock) A)] (.s (G.scope (A.pull (under (G:=G) (D:=D) F))) (D.scope A) (D.lift A F))
| box (G : World.{u}) (A : Fam (G.lock)) :
      Graph .box [(.c G), (.t (G.lock) A)] (.t G (G.boxTy A (G.choice A)))
| introBox (G : World.{u}) (A : Fam (G.lock)) (X : Val A) :
      Graph .introBox [(.c G), (.t (G.lock) A), (.m (G.lock) A X)] (.m G (G.boxTy A (G.choice A)) (G.promote A (G.choice A) X))
| includeAt (G : World.{u}) (A : Fam (G.lock)) :
      Graph .includeAt [(.c G), (.t (G.lock) A)] (.s (G.scope A) (G.extend (G.boxTy A (G.choice A))) (G.includeAt A (G.choice A)))
| recBox (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.extend (G.boxTy A (G.choice A)))) (V : Val (C.pull (G.includeAt A (G.choice A)))) :
      Graph .recBox [(.c G), (.t (G.lock) A), (.t (G.extend (G.boxTy A (G.choice A))) C), (.m (G.scope A) (C.pull (G.includeAt A (G.choice A))) V)] (.m (G.extend (G.boxTy A (G.choice A))) C (G.recBox A (G.choice A) C V))
| includeLocked (G : World.{u}) (A : Fam (G.lock)) :
      Graph .includeLocked [(.c G), (.t (G.lock) A)] (.s (G.scope A) (G.scope ((G.lock).boxTy A (G.choice A))) (G.includeLocked A (G.choice A)))
| recLocked (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope ((G.lock).boxTy A (G.choice A)))) (V : Val (C.pull (G.includeLocked A (G.choice A)))) :
      Graph .recLocked [(.c G), (.t (G.lock) A), (.t (G.scope ((G.lock).boxTy A (G.choice A))) C), (.m (G.scope A) (C.pull (G.includeLocked A (G.choice A))) V)] (.m (G.scope ((G.lock).boxTy A (G.choice A))) C (G.recLocked A (G.choice A) C V))
| pi (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
      Graph .pi [(.c G), (.t G A), (.t (G.extend A) C)] (.t G (A.pi C))
| lam (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val C) :
      Graph .lam [(.c G), (.t G A), (.t (G.extend A) C), (.m (G.extend A) C V)] (.m G (A.pi C) (A.lam C V))
| app (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (V : Val (A.pi C)) :
      Graph .app [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.pi C) V)] (.m (G.extend A) C (A.body C V))
| modalPi (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) :
      Graph .modalPi [(.c G), (.t (G.lock) A), (.t (G.scope A) C)] (.t G (G.product A C))
| modalLam (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val C) :
      Graph .modalLam [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m (G.scope A) C V)] (.m G (G.product A C) (G.abstraction A C V))
| modalOpen (G : World.{u}) (A : Fam (G.lock)) (C : Fam (G.scope A)) (V : Val (G.product A C)) :
      Graph .modalOpen [(.c G), (.t (G.lock) A), (.t (G.scope A) C), (.m G (G.product A C) V)] (.m (G.scope A) C (G.body A C V))
| one (G : World.{u}) :
      Graph .one [(.c G)] (.t G (Scope.unitType G.obj))
| star (G : World.{u}) :
      Graph .star [(.c G)] (.m G (Scope.unitType G.obj) (Scope.unitTerm G.obj))
| sigma (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) :
      Graph .sigma [(.c G), (.t G A), (.t (G.extend A) C)] (.t G (A.sigma C))
| graph (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .graph [(.c G), (.t G A), (.m G A X)] (.s G (G.extend A) (A.graph X))
| pack (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (X : Val A) (Y : Val (C.pull (A.graph X))) :
      Graph .pack [(.c G), (.t G A), (.t (G.extend A) C), (.m G A X), (.m G (C.pull (A.graph X)) Y)] (.m G (A.sigma C) (A.pack C X Y))
| fst (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (A.sigma C)) :
      Graph .fst [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.sigma C) Z)] (.m G A (A.first C Z))
| snd (G : World.{u}) (A : Fam G) (C : Fam (G.extend A)) (Z : Val (A.sigma C)) :
      Graph .snd [(.c G), (.t G A), (.t (G.extend A) C), (.m G (A.sigma C) Z)] (.m G (C.pull (A.graph (A.first C Z))) (A.second C Z))
| path (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) :
      Graph .path [(.c G), (.t G A), (.m G A X), (.m G A Y)] (.t G (A.identity X Y))
| reflAt (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .reflAt [(.c G), (.t G A), (.m G A X)] (.m G (A.identity X X) (A.refl X))
| based (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .based [(.c G), (.t G A), (.m G A X)] (.c (G.based A X))
| center (G : World.{u}) (A : Fam G) (X : Val A) :
      Graph .center [(.c G), (.t G A), (.m G A X)] (.s G (G.based A X) (A.atRefl X))
| endPath (G : World.{u}) (A : Fam G) (X : Val A) (Y : Val A) (P : Val (A.identity X Y)) :
      Graph .endPath [(.c G), (.t G A), (.m G A X), (.m G A Y), (.m G (A.identity X Y) P)] (.s G (G.based A X) (A.double X Y P))
| indPath (G : World.{u}) (A : Fam G) (X : Val A) (C : Fam (G.based A X)) (V : Val (C.pull (A.atRefl X))) :
      Graph .indPath [(.c G), (.t G A), (.m G A X), (.t (G.based A X) C), (.m G (C.pull (A.atRefl X)) V)] (.m (G.based A X) C (A.basedJ X C V))
| shiftPath (G : World.{u}) (D : World.{u}) (F : Arr G D) (A : Fam D) (X : Val A) :
      Graph .shiftPath [(.c G), (.c D), (.s G D F), (.t D A), (.m D A X)] (.s (G.based (A.pull F) (substitute X F)) (D.based A X) (A.basedLift X F))

theorem Graph.unique {o xs v w} (h : Graph.{u} o xs v) (k : Graph o xs w) : v = w := by
  cases h <;> cases k <;> rfl

open Classical in
def run (o : Op) (xs : List Value.{u}) : Value.{u} :=
  if h : ∃ v, Graph o xs v then h.choose else .bad


theorem run_of {o xs v} (h : Graph.{u} o xs v) : run o xs = v := by
  unfold run
  rw [dite_eq_left (show ∃ x, Graph o xs x from ⟨_,h⟩)]
  exact Graph.unique (Exists.choose_spec _) h


end World
end StrictFlat
end Context
end RSTT.Triangulated
