import Foundation.RSTT.Ordinary.Derived.Identity.Normalize

/-!
# Extending a value over a contractible base

The computation law is a path. For a two-variable telescope it is
important to use Σ computation to transport the type of that path.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

namespace Contractible

def extend (u : Contr B Γ A) (h : IsType B (Γ.snoc A) P) (x : HasType B Γ a A)
    (v : HasType B Γ d (P.sub (TSub.one a))) :
    Σ s : Witness B (Γ.snoc A) P,
      Path B Γ (P.sub (TSub.one a)) (s.term.sub (TSub.one a)) d := by
  let t := x.regular.out
  let r := (u.weakenContr t).typed.connect (x.wk t) t.newest
  have H : IsType B ((Γ.snoc A).snoc (A.sub TSub.shift)) (P.sub (TSub.lift TSub.shift)) :=
    h.replace ((TypedSubst.shift t.extend).lift (t.wk t).extend (.tyRefl (t.wk t)))
  have y := v.wk t
  simp only [Judgment.sub, Ty.inst_sub] at y
  have k := H.transport r y
  rw [Ty.reopen] at k
  refine ⟨k.witness, ?_⟩
  change Path _ _ _ ((Tm.transport (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
    (a.sub TSub.shift) (.var 0) (.connect (A.sub TSub.shift) (u.term.sub TSub.shift) (a.sub TSub.shift) (.var 0))
    (d.sub TSub.shift)).sub (TSub.one a)) d
  have z : TSub.comp TSub.shift (TSub.one a) = Tm.var := rfl
  rw [Tm.transport_sub, Tm.connect_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst,
    Tm.drop_inst, Ty.sub_comp _ (TSub.lift TSub.shift), TSub.lift_comp, z,
    TSub.lift_id, Ty.sub_id]
  exact ((u.typed.connectSelf x).ap (h.pathMap x v x)).concat (h.transportBeta x v).toPath

def extendPair (u : Contr B Γ (.sigma A P)) (h : IsType B ((Γ.snoc A).snoc P) C)
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a)))
    (v : HasType B Γ d (C.sub (TSub.two a b))) :
    Σ s : Witness B ((Γ.snoc A).snoc P) C,
      Path B Γ (C.sub (TSub.two a b)) (s.term.sub (TSub.two a b)) d := by
  let t := u.center.regular.out
  let z := Derivation.pair t.openSigma.1 t.openSigma.2 x y
  let H := h.replace t.splitSub
  have e := h.typeCongr t.fieldsRoundTrip
  rw [Ty.sub_id, ← Ty.sub_comp] at e
  have f := e.replace (.two x y)
  simp only [Judgment.sub, Ty.sub_comp _ TSub.pack, TSub.pack_two] at f
  let g := extend u H z (.conv v f)
  refine ⟨⟨g.1.term.sub TSub.pack, .conv (g.1.typed.replace t.packSub) (.tySym e)⟩, ?_⟩
  change Path _ _ _ ((g.1.term.sub TSub.pack).sub (TSub.two a b)) _
  rw [Tm.sub_comp, TSub.pack_two]
  exact g.2.convert (.pathEq (.tySym f) (.refl g.2.typed.regular.out.openPath.2.1)
    (.refl (.conv v f)))

end Contractible

end RSTT.Ordinary
