import ModalSTT.Structure

/-! A derived counit with a type parameter at the locked context.
The branch is the newest annotated variable, read along the key.
No equation identifying a resolved type with its annotation is used. -/
namespace RSTT.ModalSTT
namespace Raw

def target (g a : Raw) : Raw :=
  pull (ext g (box g a)) g (drop g (box g a)) (pull g (lock g) (key g) a)

def read (g a : Raw) : Raw :=
  term (ann g a) (lock (ann g a)) (key (ann g a))
    (pull (lock (ann g a)) (lock g) (under (ann g a) g (forget g a)) a) (fresh g a)

def extract (g a : Raw) : Raw := recBox g a (target g a) (read g a)

end Raw

namespace Derives
variable {th : ModalTheory} {g a : Raw} (hg : Derives th (.c g)) (ha : Derives th (.t (.lock g) a))
include hg ha

theorem target : Derives th (.t (.ext g (.box g a)) (.target g a)) :=
  .pull (.ext hg (.box hg ha)) hg (.drop hg (.box hg ha)) (.pull hg (.lock hg) (.key hg) ha)

theorem read : Derives th (.m (.ann g a)
    (.pull (.ann g a) (.ext g (.box g a)) (.includeAt g a) (.target g a)) (.read g a)) := by
  have k := ann hg ha
  have l := lock hg
  have p := forget hg ha
  have b := box hg ha
  have i := includeAt hg ha
  have q := drop hg b
  have d := ext hg b
  have s := under k hg p
  have y := term k (lock k) (key k) (pull (lock k) l s ha) (fresh hg ha)
  refine convM y (.refl _) ?_ (.refl _)
  have e := pullComp k (lock k) (key k) l s ha
  have n := congr .pull [Raw.ann g a, Raw.lock g] [a] (keyNatural k hg p)
  have w := pullComp k hg p l (key hg) ha
  have v := congr .pull [Raw.ann g a, g] [Raw.pull g (.lock g) (.key g) a] (dropInclude hg ha)
  have u := pullComp k d i hg q (pull hg l (key hg) ha)
  exact e.trans (n.trans (w.symm.trans (v.symm.trans u.symm)))

theorem extract : Derives th (.m (.ext g (.box g a)) (.target g a) (.extract g a)) :=
  .recBox hg ha (target hg ha) (read hg ha)

theorem extract_beta : Derives th (.eq
    (.term (.ann g a) (.ext g (.box g a)) (.includeAt g a) (.target g a) (.extract g a))
    (.read g a)) :=
  .recBoxBeta hg ha (target hg ha) (read hg ha)

end Derives
end RSTT.ModalSTT
