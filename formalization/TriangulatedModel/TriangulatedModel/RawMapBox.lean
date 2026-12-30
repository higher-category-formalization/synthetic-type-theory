import ModalSTT.Syntax

/-!
# The action of flat as a derived explicit substitution

A map of types is given in the extended locked context by a
term of the pulled-back target. Read the annotated variable,
apply the map by substitution, introduce and then eliminate.
-/
namespace RSTT.ModalSTT

namespace Raw

def bodyType (g a b : Raw) : Raw :=
  pull (ext (lock g) a) (lock g) (drop (lock g) a) b

def afterBox (g a b : Raw) : Raw :=
  pull (ext g (box g a)) g (drop g (box g a)) (box g b)

def inputVar (g a : Raw) : Raw :=
  pair (lock (ann g a)) (lock g) (under (ann g a) g (forget g a)) a (fresh g a)

def mappedVar (g a b f : Raw) : Raw :=
  term (lock (ann g a)) (ext (lock g) a) (inputVar g a) (bodyType g a b) f

def mappedBranch (g a b f : Raw) : Raw :=
  introBox (ann g a) (pull (lock (ann g a)) (lock g) (under (ann g a) g (forget g a)) b)
    (mappedVar g a b f)

def mapBox (g a b f : Raw) : Raw :=
  recBox g a (afterBox g a b) (mappedBranch g a b f)

end Raw

namespace Derives
variable {th : ModalTheory} {g a b f : Raw}
    (hg : Derives th (.c g)) (ha : Derives th (.t (.lock g) a))
    (hb : Derives th (.t (.lock g) b))
    (hf : Derives th (.m (.ext (.lock g) a) (.bodyType g a b) f))
include hg ha hb

theorem afterBox : Derives th (.t (.ext g (.box g a)) (.afterBox g a b)) :=
  .pull (.ext hg (.box hg ha)) hg (.drop hg (.box hg ha)) (.box hg hb)

include hf
theorem mappedVar : Derives th (.m (.lock (.ann g a))
    (.pull (.lock (.ann g a)) (.lock g) (.under (.ann g a) g (.forget g a)) b)
    (.mappedVar g a b f)) := by
  have l := lock hg
  have k := lock (ann hg ha)
  have p := under (ann hg ha) hg (forget hg ha)
  have s := pair k l p ha (fresh hg ha)
  have m := term k (ext l ha) s (pull (ext l ha) l (drop l ha) hb) hf
  refine convM m (.refl _) ?_ (.refl _)
  exact (pullComp k (ext l ha) s l (drop l ha) hb).trans
    (congr .pull [Raw.lock (.ann g a),Raw.lock g] [b] (dropPair k l p ha (fresh hg ha)))

theorem mappedBranch : Derives th (.m (.ann g a)
    (.pull (.ann g a) (.ext g (.box g a)) (.includeAt g a) (.afterBox g a b))
    (.mappedBranch g a b f)) := by
  have k := ann hg ha
  have p := forget hg ha
  have m := introBox k (pull (lock k) (lock hg) (under k hg p) hb)
    (mappedVar hg ha hb hf)
  refine convM m (.refl _) ?_ (.refl _)
  have v := congr .pull [Raw.ann g a,g] [Raw.box g b] (dropInclude hg ha)
  have w := pullComp k (ext hg (box hg ha)) (includeAt hg ha) hg
    (drop hg (box hg ha)) (box hg hb)
  exact (boxPull k hg p hb).trans (v.symm.trans w.symm)

theorem mapBox :
    Derives th (.m (.ext g (.box g a)) (.afterBox g a b) (.mapBox g a b f)) :=
  .recBox hg ha (afterBox hg ha hb) (mappedBranch hg ha hb hf)

theorem mapBox_beta : Derives th (.eq
    (.term (.ann g a) (.ext g (.box g a)) (.includeAt g a) (.afterBox g a b) (.mapBox g a b f))
    (.mappedBranch g a b f)) :=
  .recBoxBeta hg ha (afterBox hg ha hb) (mappedBranch hg ha hb hf)

end Derives
end RSTT.ModalSTT
