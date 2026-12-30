import ModalSTT.TwoBinders

/-! A motive which sees the newest path variable. -/
namespace RSTT.ModalSTT.TwoBinders.Examples
open Derives

variable (g a x s : Raw)

def proofType := Raw.pull (context g a x) (.ext g a) (.drop (.ext g a) (second g a x))
  (second g a x)
def proof := Raw.var (.ext g a) (second g a x)
def motive := Raw.path (context g a x) (proofType g a x) (proof g a x) (proof g a x)
def datum := Raw.term g (context g a x) (origin g a x s) (motive g a x)
  (.reflAt (context g a x) (proofType g a x) (proof g a x))

example {th : ModalTheory} (v : Comparison th g a x s) :
    Derives th (.m (context g a x) (motive g a x)
      (eliminate g a x s (motive g a x) (datum g a x s))) ∧
    Derives th (.eq (.term g (context g a x) (origin g a x s) (motive g a x)
      (eliminate g a x s (motive g a x) (datum g a x s))) (datum g a x s)) := by
  have h := ext v.base v.type
  have i := second_typed v.base v.type v.point
  have t := context_typed v.base v.type v.point
  have p := pull t h (drop h i) i
  have z := var h i
  have m := path t p z z
  have d := term v.base t v.basepoint m (reflAt t p z)
  exact ⟨v.typed m d,v.beta m d⟩

end RSTT.ModalSTT.TwoBinders.Examples
