import ModalUniverses.Tarski

/-! The constant-endomorphism proof of GWB 7.2. Naturality is exposed
as a premise, with a separate Reedy realization for *all* endomorphisms.
The proof is a pair of lambdas around a converted instance of this premise. -/
namespace RSTT.ModalSTT.Universe

def next := Raw.ext ctx fiber
def last := Raw.pull next ctx (.drop ctx fiber) fiber
def constant := Raw.term next ctx (.drop ctx fiber) fiber argument
def act (k x : Raw) := Raw.term ctx next (.graph ctx fiber x) last k
def specialize (f x : Raw) :=
  Raw.term ctx ctx (.pair ctx base (.drop base Points) Points x) fiber (body f)
def naturalAt (f k : Raw) :=
  Raw.path ctx fiber (specialize f (act k argument)) (act k (body f))

def op := Raw.atom 5
def proof := Raw.atom 6

inductive Test : ModalTheory where
| base {j} : Signature j → Test j
| operation : Test (.m .empty family op)

inductive WithNatural (k : Raw) : ModalTheory where
| prior {j} : Test j → WithNatural k j
| square : WithNatural k (.m ctx (naturalAt op k) proof)

variable {th : ModalTheory}
structure Data (th : ModalTheory) : Prop where
  s : Derives th (.t .empty S)
  p : Derives th (.t base Points)
  f : Derives th (.m .empty family op)

namespace Data
open Derives
variable (d : Data th)
include d

theorem b : Derives th (.c base) := .ext .empty d.s
theorem c : Derives th (.c ctx) := .ext d.b d.p
theorem a : Derives th (.t ctx fiber) := .pull d.c d.b (.drop d.b d.p) d.p
theorem x : Derives th (.m ctx fiber argument) := .var d.b d.p
theorem value : Derives th (.m ctx fiber (body op)) :=
  .app d.b d.p d.a (.app .empty d.s (.pi d.b d.p d.a) d.f)

theorem constant_typed : Derives th (.m next last constant) :=
  .term (.ext d.c d.a) d.c (.drop d.c d.a) d.a d.x

theorem constant_at {v} (hv : Derives th (.m ctx fiber v)) :
    Derives th (.eq (act constant v) argument) := by
  have e := termComp d.c (.ext d.c d.a) (.graph d.c d.a hv) d.c (.drop d.c d.a) d.a d.x
  have k := congr .compose [ctx,next,ctx] [.drop ctx fiber] (graphPair d.c d.a hv)
  have p := k.trans (dropPair d.c d.c (.id d.c) d.a
    (convM hv (.refl _) (pullId d.c d.a).symm (.refl _)))
  exact e.trans ((congr .term [ctx,ctx] [fiber,argument] p).trans (termId d.c d.a d.x))

theorem left : Derives th (.eq (specialize op (act constant argument)) (body op)) := by
  have k := congr .pair [ctx,base,.drop base Points,Points] [] (d.constant_at d.x)
  have p := k.trans (etaPair d.b d.p)
  exact (congr .term [ctx,ctx] [fiber,body op] p).trans (termId d.c d.a d.value)

theorem consequence (h : Derives th (.m ctx (naturalAt op constant) proof)) :
    Derives th (.m .empty (identity op) (.lam .empty S (.pi base Points
      (.path ctx fiber (body op) argument)) (.lam base Points (.path ctx fiber (body op) argument) proof))) := by
  have l := congr .path [ctx,fiber] [act constant (body op)] d.left
  have r := congr .path [ctx,fiber,body op] [] (d.constant_at d.value)
  have q := path d.c d.a d.value d.x
  exact .lam .empty d.s (.pi d.b d.p q)
    (.lam d.b d.p q (convM h (.refl _) (l.trans r) (.refl _)))

end Data

theorem parameters : Data Test :=
  ⟨.hyp (.base .s), .hyp (.base .points), .hyp .operation⟩

def program := Raw.lam .empty S (.pi base Points (.path ctx fiber (body op) argument))
  (.lam base Points (.path ctx fiber (body op) argument) proof)

theorem lemma72 : Derives (WithNatural constant) (.m .empty (identity op) program) :=
  Data.consequence ⟨.hyp (.prior (.base .s)), .hyp (.prior (.base .points)),
    .hyp (.prior .operation)⟩ (.hyp .square)

end RSTT.ModalSTT.Universe
