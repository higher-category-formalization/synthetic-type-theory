/-! Explicit substitutions for the id/flat fragment.
Raw expressions include all annotations. Open declarations are assumptions
on atoms at their full mixed arities. The judgment `s g d f` points from
g to d. The equality judgment compares presentations including their sorts. -/
namespace RSTT.ModalSTT
inductive Op where
| empty | lock | ext | ann | id | terminal | compose | under | key | drop | forget | pull | term | var | fresh | pair | bind | liftSub | liftAnn | box | introBox | includeAt | recBox | includeLocked | recLocked | pi | lam | app | modalPi | modalLam | modalOpen | one | star | sigma | graph | pack | fst | snd | path | reflAt | based | center | endPath | indPath | shiftPath

inductive Raw where
| atom (slot : Nat)
| call (head : Op) (args : List Raw)

namespace Raw
def empty : Raw := .call .empty []
def lock (g : Raw) : Raw := .call .lock [g]
def ext (g a : Raw) : Raw := .call .ext [g, a]
def ann (g a : Raw) : Raw := .call .ann [g, a]
def id (g : Raw) : Raw := .call .id [g]
def terminal (g : Raw) : Raw := .call .terminal [g]
def compose (g d z f k : Raw) : Raw := .call .compose [g, d, z, f, k]
def under (g d f : Raw) : Raw := .call .under [g, d, f]
def key (g : Raw) : Raw := .call .key [g]
def drop (g a : Raw) : Raw := .call .drop [g, a]
def forget (g a : Raw) : Raw := .call .forget [g, a]
def pull (g d f a : Raw) : Raw := .call .pull [g, d, f, a]
def term (g d f a x : Raw) : Raw := .call .term [g, d, f, a, x]
def var (g a : Raw) : Raw := .call .var [g, a]
def fresh (g a : Raw) : Raw := .call .fresh [g, a]
def pair (g d f a x : Raw) : Raw := .call .pair [g, d, f, a, x]
def bind (g d f a x : Raw) : Raw := .call .bind [g, d, f, a, x]
def liftSub (g d f a : Raw) : Raw := .call .liftSub [g, d, f, a]
def liftAnn (g d f a : Raw) : Raw := .call .liftAnn [g, d, f, a]
def box (g a : Raw) : Raw := .call .box [g, a]
def introBox (g a x : Raw) : Raw := .call .introBox [g, a, x]
def includeAt (g a : Raw) : Raw := .call .includeAt [g, a]
def recBox (g a c v : Raw) : Raw := .call .recBox [g, a, c, v]
def includeLocked (g a : Raw) : Raw := .call .includeLocked [g, a]
def recLocked (g a c v : Raw) : Raw := .call .recLocked [g, a, c, v]
def pi (g a c : Raw) : Raw := .call .pi [g, a, c]
def lam (g a c v : Raw) : Raw := .call .lam [g, a, c, v]
def app (g a c v : Raw) : Raw := .call .app [g, a, c, v]
def modalPi (g a c : Raw) : Raw := .call .modalPi [g, a, c]
def modalLam (g a c v : Raw) : Raw := .call .modalLam [g, a, c, v]
def modalOpen (g a c v : Raw) : Raw := .call .modalOpen [g, a, c, v]
def one (g : Raw) : Raw := .call .one [g]
def star (g : Raw) : Raw := .call .star [g]
def sigma (g a c : Raw) : Raw := .call .sigma [g, a, c]
def graph (g a x : Raw) : Raw := .call .graph [g, a, x]
def pack (g a c x y : Raw) : Raw := .call .pack [g, a, c, x, y]
def fst (g a c z : Raw) : Raw := .call .fst [g, a, c, z]
def snd (g a c z : Raw) : Raw := .call .snd [g, a, c, z]
def path (g a x y : Raw) : Raw := .call .path [g, a, x, y]
def reflAt (g a x : Raw) : Raw := .call .reflAt [g, a, x]
def based (g a x : Raw) : Raw := .call .based [g, a, x]
def center (g a x : Raw) : Raw := .call .center [g, a, x]
def endPath (g a x y p : Raw) : Raw := .call .endPath [g, a, x, y, p]
def indPath (g a x c v : Raw) : Raw := .call .indPath [g, a, x, c, v]
def shiftPath (g d f a x : Raw) : Raw := .call .shiftPath [g, d, f, a, x]
end Raw

noncomputable def Raw.fold {T : Type u} (env : Nat → T) (ops : Op → List T → T) : Raw → T :=
  Raw.rec (motive_1 := fun _ => T) (motive_2 := fun _ => List T)
    env (fun o _ vs => ops o vs) [] (fun _ _ v vs => v :: vs)

theorem Raw.fold_call {T : Type u} (env : Nat → T) (ops : Op → List T → T) (o) (xs) :
    Raw.fold env ops (.call o xs) = ops o (xs.map (Raw.fold env ops)) := by
  change ops o (Raw.rec_1 (motive_1 := fun _ => T) (motive_2 := fun _ => List T)
    env (fun o _ vs => ops o vs) [] (fun _ _ v vs => v :: vs) xs) = _
  apply congrArg (ops o)
  induction xs with
| nil => rfl
| cons x xs ih => exact congrArg (List.cons (Raw.fold env ops x)) ih

noncomputable def Raw.subst (σ : Nat → Raw) : Raw → Raw := Raw.fold σ .call


inductive Fact (T : Type u) where
| c (g : T)
| s (g d f : T)
| t (g a : T)
| m (g a x : T)
| eq (x y : T)

def Fact.map {T : Type u} {U : Type v} (f : T → U) : Fact T → Fact U := fun j => match j with
| .c g => .c (f g)
| .s g d x => .s (f g) (f d) (f x)
| .t g a => .t (f g) (f a)
| .m g a x => .m (f g) (f a) (f x)
| .eq x y => .eq (f x) (f y)

abbrev ModalTheory := Fact Raw → Prop

inductive Derives (th : ModalTheory) : Fact Raw → Prop where
| hyp {j : Fact Raw} : th j → Derives th j
| refl (x : Raw) : Derives th (.eq x x)
| symm {x y} : Derives th (.eq x y) → Derives th (.eq y x)
| trans {x y z} : Derives th (.eq x y) → Derives th (.eq y z) → Derives th (.eq x z)
| congr (o) (l r : List Raw) {x y} : Derives th (.eq x y) →
      Derives th (.eq (.call o (l ++ x :: r)) (.call o (l ++ y :: r)))
| convC {g h} : Derives th (.c g) → Derives th (.eq g h) → Derives th (.c h)
| convS {g d f g' d' f'} : Derives th (.s g d f) → Derives th (.eq g g') → Derives th (.eq d d') →
      Derives th (.eq f f') → Derives th (.s g' d' f')
| convT {g a g' a'} : Derives th (.t g a) → Derives th (.eq g g') → Derives th (.eq a a') → Derives th (.t g' a')
| convM {g a x g' a' x'} : Derives th (.m g a x) → Derives th (.eq g g') → Derives th (.eq a a') →
      Derives th (.eq x x') → Derives th (.m g' a' x')
| empty :
      Derives th (.c Raw.empty)
| lock {g : Raw} :
      Derives th (.c g) →
      Derives th (.c (Raw.lock g))
| ext {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.c (Raw.ext g a))
| ann {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.c (Raw.ann g a))
| id {g : Raw} :
      Derives th (.c g) →
      Derives th (.s g g (Raw.id g))
| terminal {g : Raw} :
      Derives th (.c g) →
      Derives th (.s g Raw.empty (Raw.terminal g))
| compose {g d z f k : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.c z) →
      Derives th (.s g d f) →
      Derives th (.s d z k) →
      Derives th (.s g z (Raw.compose g d z f k))
| under {g d f : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.s (Raw.lock g) (Raw.lock d) (Raw.under g d f))
| key {g : Raw} :
      Derives th (.c g) →
      Derives th (.s g (Raw.lock g) (Raw.key g))
| drop {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.s (Raw.ext g a) g (Raw.drop g a))
| forget {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.s (Raw.ann g a) g (Raw.forget g a))
| pull {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.t g (Raw.pull g d f a))
| term {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m d a x) →
      Derives th (.m g (Raw.pull g d f a) (Raw.term g d f a x))
| var {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m (Raw.ext g a) (Raw.pull (Raw.ext g a) g (Raw.drop g a) a) (Raw.var g a))
| fresh {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.m (Raw.lock (Raw.ann g a)) (Raw.pull (Raw.lock (Raw.ann g a)) (Raw.lock g) (Raw.under (Raw.ann g a) g (Raw.forget g a)) a) (Raw.fresh g a))
| pair {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m g (Raw.pull g d f a) x) →
      Derives th (.s g (Raw.ext d a) (Raw.pair g d f a x))
| bind {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.m (Raw.lock g) (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) x) →
      Derives th (.s g (Raw.ann d a) (Raw.bind g d f a x))
| leftId {g d f : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.eq (Raw.compose g d d f (Raw.id d)) f)
| rightId {g d f : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.eq (Raw.compose g g d (Raw.id g) f) f)
| assoc {g d f z k w u : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.c z) →
      Derives th (.s d z k) →
      Derives th (.c w) →
      Derives th (.s z w u) →
      Derives th (.eq (Raw.compose g z w (Raw.compose g d z f k) u) (Raw.compose g d w f (Raw.compose d z w k u)))
| terminalUnique {g f : Raw} :
      Derives th (.c g) →
      Derives th (.s g Raw.empty f) →
      Derives th (.eq f (Raw.terminal g))
| pullId {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.eq (Raw.pull g g (Raw.id g) a) a)
| pullComp {g d f z k a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.c z) →
      Derives th (.s d z k) →
      Derives th (.t z a) →
      Derives th (.eq (Raw.pull g d f (Raw.pull d z k a)) (Raw.pull g z (Raw.compose g d z f k) a))
| termId {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.eq (Raw.term g g (Raw.id g) a x) x)
| termComp {g d f z k a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.c z) →
      Derives th (.s d z k) →
      Derives th (.t z a) →
      Derives th (.m z a x) →
      Derives th (.eq (Raw.term g d f (Raw.pull d z k a) (Raw.term d z k a x)) (Raw.term g z (Raw.compose g d z f k) a x))
| lockTwice {g : Raw} :
      Derives th (.c g) →
      Derives th (.eq (Raw.lock (Raw.lock g)) (Raw.lock g))
| underId {g : Raw} :
      Derives th (.c g) →
      Derives th (.eq (Raw.under g g (Raw.id g)) (Raw.id (Raw.lock g)))
| underComp {g d f z k : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.c z) →
      Derives th (.s d z k) →
      Derives th (.eq (Raw.under g z (Raw.compose g d z f k)) (Raw.compose (Raw.lock g) (Raw.lock d) (Raw.lock z) (Raw.under g d f) (Raw.under d z k)))
| underTwice {g d f : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.eq (Raw.under (Raw.lock g) (Raw.lock d) (Raw.under g d f)) (Raw.under g d f))
| keyNatural {g d f : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.eq (Raw.compose g (Raw.lock g) (Raw.lock d) (Raw.key g) (Raw.under g d f)) (Raw.compose g d (Raw.lock d) f (Raw.key d)))
| keyLocked {g : Raw} :
      Derives th (.c g) →
      Derives th (.eq (Raw.key (Raw.lock g)) (Raw.id (Raw.lock g)))
| underKey {g : Raw} :
      Derives th (.c g) →
      Derives th (.eq (Raw.under g (Raw.lock g) (Raw.key g)) (Raw.id (Raw.lock g)))
| dropPair {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m g (Raw.pull g d f a) x) →
      Derives th (.eq (Raw.compose g (Raw.ext d a) d (Raw.pair g d f a x) (Raw.drop d a)) f)
| varPair {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m g (Raw.pull g d f a) x) →
      Derives th (.eq (Raw.term g (Raw.ext d a) (Raw.pair g d f a x) (Raw.pull (Raw.ext d a) d (Raw.drop d a) a) (Raw.var d a)) x)
| etaPair {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.eq (Raw.pair (Raw.ext g a) g (Raw.drop g a) a (Raw.var g a)) (Raw.id (Raw.ext g a)))
| forgetBind {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.m (Raw.lock g) (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) x) →
      Derives th (.eq (Raw.compose g (Raw.ann d a) d (Raw.bind g d f a x) (Raw.forget d a)) f)
| freshBind {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.m (Raw.lock g) (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) x) →
      Derives th (.eq (Raw.term (Raw.lock g) (Raw.lock (Raw.ann d a)) (Raw.under g (Raw.ann d a) (Raw.bind g d f a x)) (Raw.pull (Raw.lock (Raw.ann d a)) (Raw.lock d) (Raw.under (Raw.ann d a) d (Raw.forget d a)) a) (Raw.fresh d a)) x)
| etaBind {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.eq (Raw.bind (Raw.ann g a) g (Raw.forget g a) a (Raw.fresh g a)) (Raw.id (Raw.ann g a)))
| liftSub {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.s (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) (Raw.liftSub g d f a))
| liftAnn {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.s (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.ann d a) (Raw.liftAnn g d f a))
| box {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t g (Raw.box g a))
| introBox {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.m (Raw.lock g) a x) →
      Derives th (.m g (Raw.box g a) (Raw.introBox g a x))
| boxPull {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.eq (Raw.box g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.pull g d f (Raw.box d a)))
| introPull {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.m (Raw.lock d) a x) →
      Derives th (.eq (Raw.introBox g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) (Raw.term (Raw.lock g) (Raw.lock d) (Raw.under g d f) a x)) (Raw.term g d f (Raw.box d a) (Raw.introBox d a x)))
| includeAt {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.s (Raw.ann g a) (Raw.ext g (Raw.box g a)) (Raw.includeAt g a))
| recBox {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ext g (Raw.box g a)) c) →
      Derives th (.m (Raw.ann g a) (Raw.pull (Raw.ann g a) (Raw.ext g (Raw.box g a)) (Raw.includeAt g a) c) v) →
      Derives th (.m (Raw.ext g (Raw.box g a)) c (Raw.recBox g a c v))
| recBoxBeta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ext g (Raw.box g a)) c) →
      Derives th (.m (Raw.ann g a) (Raw.pull (Raw.ann g a) (Raw.ext g (Raw.box g a)) (Raw.includeAt g a) c) v) →
      Derives th (.eq (Raw.term (Raw.ann g a) (Raw.ext g (Raw.box g a)) (Raw.includeAt g a) c (Raw.recBox g a c v)) v)
| includeLocked {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.s (Raw.ann g a) (Raw.ann g (Raw.box (Raw.lock g) a)) (Raw.includeLocked g a))
| recLocked {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g (Raw.box (Raw.lock g) a)) c) →
      Derives th (.m (Raw.ann g a) (Raw.pull (Raw.ann g a) (Raw.ann g (Raw.box (Raw.lock g) a)) (Raw.includeLocked g a) c) v) →
      Derives th (.m (Raw.ann g (Raw.box (Raw.lock g) a)) c (Raw.recLocked g a c v))
| recLockedBeta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g (Raw.box (Raw.lock g) a)) c) →
      Derives th (.m (Raw.ann g a) (Raw.pull (Raw.ann g a) (Raw.ann g (Raw.box (Raw.lock g) a)) (Raw.includeLocked g a) c) v) →
      Derives th (.eq (Raw.term (Raw.ann g a) (Raw.ann g (Raw.box (Raw.lock g) a)) (Raw.includeLocked g a) c (Raw.recLocked g a c v)) v)
| pi {g a c : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.t g (Raw.pi g a c))
| lam {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m (Raw.ext g a) c v) →
      Derives th (.m g (Raw.pi g a c) (Raw.lam g a c v))
| app {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g (Raw.pi g a c) v) →
      Derives th (.m (Raw.ext g a) c (Raw.app g a c v))
| piBeta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m (Raw.ext g a) c v) →
      Derives th (.eq (Raw.app g a c (Raw.lam g a c v)) v)
| piEta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g (Raw.pi g a c) v) →
      Derives th (.eq (Raw.lam g a c (Raw.app g a c v)) v)
| piPull {g d f a c : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.t (Raw.ext d a) c) →
      Derives th (.eq (Raw.pi g (Raw.pull g d f a) (Raw.pull (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) (Raw.liftSub g d f a) c)) (Raw.pull g d f (Raw.pi d a c)))
| modalPi {g a c : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g a) c) →
      Derives th (.t g (Raw.modalPi g a c))
| modalLam {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g a) c) →
      Derives th (.m (Raw.ann g a) c v) →
      Derives th (.m g (Raw.modalPi g a c) (Raw.modalLam g a c v))
| modalOpen {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g a) c) →
      Derives th (.m g (Raw.modalPi g a c) v) →
      Derives th (.m (Raw.ann g a) c (Raw.modalOpen g a c v))
| modalPiBeta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g a) c) →
      Derives th (.m (Raw.ann g a) c v) →
      Derives th (.eq (Raw.modalOpen g a c (Raw.modalLam g a c v)) v)
| modalPiEta {g a c v : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.t (Raw.ann g a) c) →
      Derives th (.m g (Raw.modalPi g a c) v) →
      Derives th (.eq (Raw.modalLam g a c (Raw.modalOpen g a c v)) v)
| modalPiPull {g d f a c : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.t (Raw.ann d a) c) →
      Derives th (.eq (Raw.modalPi g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) (Raw.pull (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.ann d a) (Raw.liftAnn g d f a) c)) (Raw.pull g d f (Raw.modalPi d a c)))
| one {g : Raw} :
      Derives th (.c g) →
      Derives th (.t g (Raw.one g))
| star {g : Raw} :
      Derives th (.c g) →
      Derives th (.m g (Raw.one g) (Raw.star g))
| sigma {g a c : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.t g (Raw.sigma g a c))
| graph {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.s g (Raw.ext g a) (Raw.graph g a x))
| pack {g a c x y : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g a x) →
      Derives th (.m g (Raw.pull g (Raw.ext g a) (Raw.graph g a x) c) y) →
      Derives th (.m g (Raw.sigma g a c) (Raw.pack g a c x y))
| fst {g a c z : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g (Raw.sigma g a c) z) →
      Derives th (.m g a (Raw.fst g a c z))
| snd {g a c z : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g (Raw.sigma g a c) z) →
      Derives th (.m g (Raw.pull g (Raw.ext g a) (Raw.graph g a (Raw.fst g a c z)) c) (Raw.snd g a c z))
| fstBeta {g a c x y : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g a x) →
      Derives th (.m g (Raw.pull g (Raw.ext g a) (Raw.graph g a x) c) y) →
      Derives th (.eq (Raw.fst g a c (Raw.pack g a c x y)) x)
| sndBeta {g a c x y : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g a x) →
      Derives th (.m g (Raw.pull g (Raw.ext g a) (Raw.graph g a x) c) y) →
      Derives th (.eq (Raw.snd g a c (Raw.pack g a c x y)) y)
| sigmaEta {g a c z : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.t (Raw.ext g a) c) →
      Derives th (.m g (Raw.sigma g a c) z) →
      Derives th (.eq (Raw.pack g a c (Raw.fst g a c z) (Raw.snd g a c z)) z)
| sigmaPull {g d f a c : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.t (Raw.ext d a) c) →
      Derives th (.eq (Raw.sigma g (Raw.pull g d f a) (Raw.pull (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) (Raw.liftSub g d f a) c)) (Raw.pull g d f (Raw.sigma d a c)))
| path {g a x y : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.m g a y) →
      Derives th (.t g (Raw.path g a x y))
| reflAt {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.m g (Raw.path g a x x) (Raw.reflAt g a x))
| based {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.c (Raw.based g a x))
| center {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.s g (Raw.based g a x) (Raw.center g a x))
| endPath {g a x y p : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.m g a y) →
      Derives th (.m g (Raw.path g a x y) p) →
      Derives th (.s g (Raw.based g a x) (Raw.endPath g a x y p))
| centerRefl {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.eq (Raw.endPath g a x x (Raw.reflAt g a x)) (Raw.center g a x))
| indPath {g a x c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.t (Raw.based g a x) c) →
      Derives th (.m g (Raw.pull g (Raw.based g a x) (Raw.center g a x) c) v) →
      Derives th (.m (Raw.based g a x) c (Raw.indPath g a x c v))
| indBeta {g a x c v : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.t (Raw.based g a x) c) →
      Derives th (.m g (Raw.pull g (Raw.based g a x) (Raw.center g a x) c) v) →
      Derives th (.eq (Raw.term g (Raw.based g a x) (Raw.center g a x) c (Raw.indPath g a x c v)) v)
| pathPull {g d f a x y : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m d a x) →
      Derives th (.m d a y) →
      Derives th (.eq (Raw.path g (Raw.pull g d f a) (Raw.term g d f a x) (Raw.term g d f a y)) (Raw.pull g d f (Raw.path d a x y)))
| shiftPath {g d f a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m d a x) →
      Derives th (.s (Raw.based g (Raw.pull g d f a) (Raw.term g d f a x)) (Raw.based d a x) (Raw.shiftPath g d f a x))
| jPull {g d f a x c v : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.m d a x) →
      Derives th (.t (Raw.based d a x) c) →
      Derives th (.m d (Raw.pull d (Raw.based d a x) (Raw.center d a x) c) v) →
      Derives th (.eq (Raw.indPath g (Raw.pull g d f a) (Raw.term g d f a x) (Raw.pull (Raw.based g (Raw.pull g d f a) (Raw.term g d f a x)) (Raw.based d a x) (Raw.shiftPath g d f a x) c) (Raw.term g d f (Raw.pull d (Raw.based d a x) (Raw.center d a x) c) v)) (Raw.term (Raw.based g (Raw.pull g d f a) (Raw.term g d f a x)) (Raw.based d a x) (Raw.shiftPath g d f a x) c (Raw.indPath d a x c v)))
| dropInclude {g a : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.eq (Raw.compose (Raw.ann g a) (Raw.ext g (Raw.box g a)) g (Raw.includeAt g a) (Raw.drop g (Raw.box g a))) (Raw.forget g a))
| pairComp {g d f z k a x : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.c z) →
      Derives th (.s d z k) →
      Derives th (.t z a) →
      Derives th (.m d (Raw.pull d z k a) x) →
      Derives th (.eq (Raw.compose g d (Raw.ext z a) f (Raw.pair d z k a x)) (Raw.pair g z (Raw.compose g d z f k) a (Raw.term g d f (Raw.pull d z k a) x)))
| graphPair {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t g a) →
      Derives th (.m g a x) →
      Derives th (.eq (Raw.graph g a x) (Raw.pair g g (Raw.id g) a x))
| raiseDrop {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.eq (Raw.compose (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) d (Raw.liftSub g d f a) (Raw.drop d a)) (Raw.compose (Raw.ext g (Raw.pull g d f a)) g d (Raw.drop g (Raw.pull g d f a)) f))
| raiseForget {g d f a : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.eq (Raw.compose (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.ann d a) d (Raw.liftAnn g d f a) (Raw.forget d a)) (Raw.compose (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) g d (Raw.forget g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) f))
| lamPull {g d f a c v : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t d a) →
      Derives th (.t (Raw.ext d a) c) →
      Derives th (.m (Raw.ext d a) c v) →
      Derives th (.eq (Raw.lam g (Raw.pull g d f a) (Raw.pull (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) (Raw.liftSub g d f a) c) (Raw.term (Raw.ext g (Raw.pull g d f a)) (Raw.ext d a) (Raw.liftSub g d f a) c v)) (Raw.term g d f (Raw.pi d a c) (Raw.lam d a c v)))
| modalLamPull {g d f a c v : Raw} :
      Derives th (.c g) →
      Derives th (.c d) →
      Derives th (.s g d f) →
      Derives th (.t (Raw.lock d) a) →
      Derives th (.t (Raw.ann d a) c) →
      Derives th (.m (Raw.ann d a) c v) →
      Derives th (.eq (Raw.modalLam g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a) (Raw.pull (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.ann d a) (Raw.liftAnn g d f a) c) (Raw.term (Raw.ann g (Raw.pull (Raw.lock g) (Raw.lock d) (Raw.under g d f) a)) (Raw.ann d a) (Raw.liftAnn g d f a) c v)) (Raw.term g d f (Raw.modalPi d a c) (Raw.modalLam d a c v)))
| boxAt {g a x : Raw} :
      Derives th (.c g) →
      Derives th (.t (Raw.lock g) a) →
      Derives th (.m (Raw.lock g) a x) →
      Derives th (.eq (Raw.compose g (Raw.ann g a) (Raw.ext g (Raw.box g a)) (Raw.bind g g (Raw.id g) a x) (Raw.includeAt g a)) (Raw.graph g (Raw.box g a) (Raw.introBox g a x)))

end RSTT.ModalSTT
