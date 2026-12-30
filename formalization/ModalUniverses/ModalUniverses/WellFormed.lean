import ModalUniverses.Naturality
import ModalSTT.Regularity

/-! The signature used in the parametricity argument is regular. In particular,
its square is well typed before any semantic interpretation is chosen. -/
namespace RSTT.ModalSTT
namespace Universe

open Derives
variable {th : ModalTheory}

theorem regular : Regular Signature := by
  intro j h
  cases h with
  | u | s => exact Derives.empty
  | el => exact Derives.ext .empty (.hyp Signature.u)
  | points => exact Derives.ext .empty (.hyp Signature.s)
  | inclusion => exact codes (.ext .empty (.hyp Signature.s)) (.hyp Signature.u)

theorem presupposes {j} (h : Presupposes th j) {ψ : ModalTheory} (k : ∀ p, th p → ψ p) :
    Presupposes ψ j := by
  cases j with
  | t | m => exact weaken k h
  | s => exact ⟨weaken k h.1,weaken k h.2⟩
  | _ => trivial

theorem regularTest : Regular Test := by
  intro j h
  cases h with
  | base v => exact presupposes (regular _ v) (fun _ => Test.base)
  | operation => exact operation.weaken (fun _ => Test.base)

namespace Data
variable (d : Data th)
include d

theorem act_typed {k v} (hk : Derives th (.m next last k)) (hv : Derives th (.m ctx fiber v)) :
    Derives th (.m ctx fiber (act k v)) := by
  have n := ext d.c d.a
  have g := graph d.c d.a hv
  have l := pull n d.c (drop d.c d.a) d.a
  have e := pullComp d.c n g d.c (drop d.c d.a) d.a
  have z := congr .compose [ctx,next,ctx] [.drop ctx fiber] (graphPair d.c d.a hv)
  have p := z.trans (dropPair d.c d.c (.id d.c) d.a
    (convM hv (.refl _) (pullId d.c d.a).symm (.refl _)))
  have q := e.trans ((congr .pull [ctx,ctx] [fiber] p).trans (pullId d.c d.a))
  exact convM (term d.c n g l hk) (.refl _) q (.refl _)

theorem specialize_typed {v} (hv : Derives th (.m ctx fiber v)) :
    Derives th (.m ctx fiber (specialize op v)) := by
  have s := pair d.c d.b (drop d.b d.p) d.p hv
  have e := pullComp d.c d.c s d.b (drop d.b d.p) d.p
  have p := dropPair d.c d.b (drop d.b d.p) d.p hv
  exact convM (term d.c d.c s d.a d.value) (.refl _)
    (e.trans (congr .pull [ctx,base] [Points] p)) (.refl _)

theorem square_typed {k} (hk : Derives th (.m next last k)) :
    Derives th (.t ctx (naturalAt op k)) :=
  .path d.c d.a (d.specialize_typed (d.act_typed hk d.x)) (d.act_typed hk d.value)

end Data

theorem regularSquare {k} (hk : Derives Test (.m next last k)) : Regular (WithNatural k) := by
  intro j h
  cases h with
  | prior v => exact presupposes (regularTest _ v) (fun _ => WithNatural.prior)
  | square => exact (parameters.square_typed hk).weaken (fun _ => WithNatural.prior)

theorem regularConstant : Regular (WithNatural constant) :=
  regularSquare parameters.constant_typed

theorem resultType : Derives (WithNatural constant) (.t .empty (identity op)) :=
  lemma72.typeOf regularConstant

end Universe
end RSTT.ModalSTT
