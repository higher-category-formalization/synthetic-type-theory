import ModalSTT.Extract

/-! Contextual Tarski universes as an extension of the signature.
A decoding family lives over the generic code. `atCode` is the
substitution classifying a term in an arbitrary context. -/
namespace RSTT.ModalSTT
namespace Raw
def codes (g u : Raw) := pull g empty (terminal g) u
def atCode (g u x : Raw) := pair g empty (terminal g) u x
def decode (g u d x : Raw) := pull g (ext empty u) (atCode g u x) d
end Raw

namespace Derives
variable {th : ModalTheory} {g h f u d x : Raw}

theorem codes (hg : Derives th (.c g)) (hu : Derives th (.t .empty u)) :
    Derives th (.t g (.codes g u)) :=
  .pull hg .empty (.terminal hg) hu

theorem atCode (hg : Derives th (.c g)) (hu : Derives th (.t .empty u))
    (hx : Derives th (.m g (.codes g u) x)) :
    Derives th (.s g (.ext .empty u) (.atCode g u x)) :=
  .pair hg .empty (.terminal hg) hu hx

theorem decode (hg : Derives th (.c g)) (hu : Derives th (.t .empty u))
    (hd : Derives th (.t (.ext .empty u) d)) (hx : Derives th (.m g (.codes g u) x)) :
    Derives th (.t g (.decode g u d x)) :=
  .pull hg (.ext .empty hu) (.atCode hg hu hx) hd

theorem codes_pull (hh : Derives th (.c h)) (hg : Derives th (.c g)) (hf : Derives th (.s h g f))
    (hu : Derives th (.t .empty u)) :
    Derives th (.eq (.pull h g f (.codes g u)) (.codes h u)) :=
  (pullComp hh hg hf .empty (.terminal hg) hu).trans
    (congr .pull [h,.empty] [u] (terminalUnique hh (compose hh hg .empty hf (.terminal hg))))

theorem code_sub (hh : Derives th (.c h)) (hg : Derives th (.c g)) (hf : Derives th (.s h g f))
    (hu : Derives th (.t .empty u)) (hx : Derives th (.m g (.codes g u) x)) :
    Derives th (.m h (.codes h u) (.term h g f (.codes g u) x)) :=
  convM (term hh hg hf (codes hg hu) hx) (.refl _) (codes_pull hh hg hf hu) (.refl _)

theorem decode_pull (hh : Derives th (.c h)) (hg : Derives th (.c g)) (hf : Derives th (.s h g f))
    (hu : Derives th (.t .empty u)) (hd : Derives th (.t (.ext .empty u) d))
    (hx : Derives th (.m g (.codes g u) x)) :
    Derives th (.eq (.pull h g f (.decode g u d x))
      (.decode h u d (.term h g f (.codes g u) x))) := by
  have i := terminalUnique hh (compose hh hg .empty hf (.terminal hg))
  have k := pairComp hh hg hf .empty (.terminal hg) hu hx
  have z := k.trans (congr .pair [h,.empty] [u,.term h g f (.codes g u) x] i)
  exact (pullComp hh hg hf (.ext .empty hu) (atCode hg hu hx) hd).trans
    (congr .pull [h,.ext .empty u] [d] z)

end Derives

namespace Universe
def U := Raw.atom 0
def S := Raw.atom 1
def El := Raw.atom 2
def Points := Raw.atom 3
def embed := Raw.atom 4

inductive Signature : ModalTheory where
| u : Signature (.t .empty U)
| s : Signature (.t .empty S)
| el : Signature (.t (.ext .empty U) El)
| points : Signature (.t (.ext .empty S) Points)
| inclusion : Signature (.m (.ext .empty S) (.codes (.ext .empty S) U) embed)

def change (g x : Raw) := Raw.term g (.ext .empty S) (.atCode g S x) (.codes (.ext .empty S) U) embed

theorem change_typed {g x} (hg : Derives Signature (.c g)) (hx : Derives Signature (.m g (.codes g S) x)) :
    Derives Signature (.m g (.codes g U) (change g x)) :=
  .code_sub hg (.ext .empty (.hyp .s)) (.atCode hg (.hyp .s) hx) (.hyp .u) (.hyp .inclusion)

theorem forgetSpace {g x} (hg : Derives Signature (.c g)) (hx : Derives Signature (.m g (.codes g S) x)) :
    Derives Signature (.t g (.decode g U El (change g x))) :=
  .decode hg (.hyp .u) (.hyp .el) (change_typed hg hx)

theorem elSpace {g x} (hg : Derives Signature (.c g)) (hx : Derives Signature (.m g (.codes g S) x)) :
    Derives Signature (.t g (.decode g S Points x)) :=
  .decode hg (.hyp .s) (.hyp .points) hx

/-- The two binders of the polymorphic operation and its pointwise identity. -/
def base := Raw.ext .empty S
def ctx := Raw.ext base Points
def fiber := Raw.pull ctx base (.drop base Points) Points
def argument := Raw.var base Points
def arrows := Raw.pi base Points fiber
def family := Raw.pi .empty S arrows
def body (f : Raw) := Raw.app base Points fiber (.app .empty S arrows f)
def identity (f : Raw) := Raw.pi .empty S (.pi base Points (.path ctx fiber (body f) argument))

theorem operation : Derives Signature (.t .empty family) := by
  have s : Derives Signature (.t .empty S) := .hyp .s
  have x : Derives Signature (.t base Points) := .hyp .points
  have b := Derives.ext .empty s
  exact .pi .empty s (.pi b x (.pull (.ext b x) b (.drop b x) x))

theorem body_typed {f} (hf : Derives Signature (.m .empty family f)) :
    Derives Signature (.m ctx fiber (body f)) := by
  have s : Derives Signature (.t .empty S) := .hyp .s
  have x : Derives Signature (.t base Points) := .hyp .points
  have b := Derives.ext .empty s
  have z := Derives.pull (.ext b x) b (.drop b x) x
  exact .app b x z (.app .empty s (.pi b x z) hf)

theorem pointwise {f} (hf : Derives Signature (.m .empty family f)) :
    Derives Signature (.t .empty (identity f)) := by
  have s : Derives Signature (.t .empty S) := .hyp .s
  have x : Derives Signature (.t base Points) := .hyp .points
  have b := Derives.ext .empty s
  have z := Derives.pull (.ext b x) b (.drop b x) x
  exact .pi .empty s (.pi b x (.path (.ext b x) z (body_typed hf) (.var b x)))

end Universe
end RSTT.ModalSTT
