import Foundation.RSTT.Ordinary.Tuples

/-!
# Structural rules across the three contexts

Point substitutions transport all faces. Changes of hypotheses preserve
the cube context. The ordinary exchange rule below requires the two types
to be formed in the common prefix. Use `Over.fit` to carry either ordinary
rule across a dependent suffix.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

variable {z : Judgment S n m} {ρ : PSub S n k} {U : Base T k} {Υ : CubeCtx S k}
  {p q : Tope S n}

def Base.ps (B : Base T n) (Υ : CubeCtx S k) (ρ : PSub S n k) : Base T k :=
  ⟨Υ, TopeCtx.subst ρ B.faces⟩

def BaseMap.ofPoints (w : WF B.cube B.faces) (h : TypedSub B.cube Υ ρ) :
    BaseMap B (B.ps Υ ρ) ρ :=
  ⟨h, w.subst h, fun _ i => bySlot (w.subst h) (i.map (Tope.subst ρ))⟩

namespace Derivation

def substPoints (d : Derivation B Γ z) (h : TypedSub B.cube Υ ρ) :
    Derivation (B.ps Υ ρ) (Γ.ps ρ) (z.ps ρ) :=
  d.rebase (.ofPoints d.regular.ctx.wf h)

def renamePoints {r : Ren n k} (d : Derivation B Γ z) (h : TypedRen B.cube Υ r) :
    Derivation (B.ps Υ (.ofRen r)) (Γ.ps (.ofRen r)) (z.ps (.ofRen r)) :=
  d.substPoints h.toSub

def weakenPoint (d : Derivation B Γ z) (I : Cube S) :
    Derivation (B.up I) (Γ.ps .weaken) (z.ps .weaken) :=
  d.rebase (.weaken d.regular.ctx.wf I)

variable {Ξ : CubeCtx S n} {I J : Cube S} {Φ : TopeCtx S (n+2)}
  {Δ : Ctx S (n+2) m} {j : Judgment S (n+2) m}

def exchangePoints (d : Derivation (T := T) ⟨(Ξ.push I).push J, Φ⟩ Δ j) :
    Derivation (T := T) ⟨(Ξ.push J).push I, TopeCtx.rename Ren.exchange Φ⟩
      (Δ.ps (.ofRen Ren.exchange)) (j.ps (.ofRen Ren.exchange)) :=
  d.renamePoints (.exchange Ξ I J)

def contractPoints (d : Derivation (T := T) ⟨(Ξ.push I).push I, Φ⟩ Δ j) :
    Derivation (T := T) ⟨Ξ.push I, TopeCtx.rename Ren.contract Φ⟩
      (Δ.ps (.ofRen Ren.contract)) (j.ps (.ofRen Ren.contract)) :=
  d.renamePoints (.contract Ξ I)

def relabel {Ψ : TopeCtx S n} (d : Derivation B Γ z) (w : WF B.cube Ψ)
    (f : Relabel B.faces Ψ) : Derivation (T := T) ⟨B.cube, Ψ⟩ Γ z :=
  d.changeFaces w fun p i => bySlot w (f p i)

def weakenFace (d : Derivation B Γ z) (f : Form B.cube p) : Derivation (B.add p) Γ z :=
  d.addHyp d.regular.ctx f

def dropTop (d : Derivation (B.add .top) Γ z) : Derivation B Γ z :=
  d.cut ⟨d.regular.ctx.wf.tail, .truth⟩

/-- The two directions for conjunction on RS v5 p. 9, for every judgment. -/
def mergeFaces (d : Derivation ((B.add p).add q) Γ z) :
    Derivation (B.add (.conj p q)) Γ z := by
  let w := d.regular.ctx.wf
  let f := Form.conj w.tail.head w.head
  let v := w.tail.tail.cons f
  refine d.changeFaces v ?_
  intro r i
  cases i with
  | here => exact ⟨v, .right (.hyp .here f)⟩
  | there j =>
    cases j with
    | here => exact ⟨v, .left (.hyp .here f)⟩
    | there k => exact bySlot v (.there k)

def splitFaces (d : Derivation (B.add (.conj p q)) Γ z) :
    Derivation ((B.add p).add q) Γ z := by
  let w := d.regular.ctx.wf
  have f : Form B.cube p ∧ Form B.cube q := by
    cases w.head with
    | conj hp hq => exact ⟨hp, hq⟩
  let v := (w.tail.cons f.1).cons f.2
  refine d.changeFaces v ?_
  intro r i
  cases i with
  | here => exact ⟨v, .conj (.hyp (.there .here) f.1) (.hyp .here f.2)⟩
  | there j => exact bySlot v (.there (.there j))

def exchangeFaces (d : Derivation ((B.add p).add q) Γ z) :
    Derivation ((B.add q).add p) Γ z :=
  let w := d.regular.ctx.wf
  d.relabel ((w.tail.tail.cons w.head).cons w.tail.head) .exchange

def contractFaces (d : Derivation ((B.add p).add p) Γ z) : Derivation (B.add p) Γ z :=
  d.relabel d.regular.ctx.wf.tail .contract

end Derivation

def TSub.ofRen (r : Ren m l) : TSub S n m l := fun i => .var (r i)

theorem Tm.ren_eq (t : Tm S n m) (r : Ren m l) : t.ren r = t.sub (.ofRen r) := by
  have h := t.sub_ren Tm.var r
  rw [sub_id] at h
  exact h

@[simp] theorem Tm.ren_id (t : Tm S n m) : t.ren id = t :=
  (t.ren_eq id).trans t.sub_id

def Derivation.rename {r : Ren m l} (d : Derivation B Γ z)
    (h : TypedSubst B Γ Θ (.ofRen r)) : Derivation B Θ (z.sub (.ofRen r)) :=
  d.replace h

def TypedSubst.exchange {C : Ty S n m} (a : IsType B Γ A) (c : IsType B Γ C) :
    TypedSubst B ((Γ.snoc A).snoc (C.sub TSub.shift))
      ((Γ.snoc C).snoc (A.sub TSub.shift)) (.ofRen Ren.exchange) := by
  let w := Derivation.snoc c.regular.ctx c
  let v := Derivation.snoc w (a.weaken w)
  let h := (TypedSubst.shift w).comp (.shift v)
  have x : HasType B ((Γ.snoc C).snoc (A.sub TSub.shift)) (.var 0) (A.sub TSub.dropTwo) := by
    unfold TSub.dropTwo
    rw [← Ty.sub_comp]
    exact .var v 0
  have e : (TSub.ofRen Ren.exchange : TSub S n (m+2) (m+2)) =
      TSub.snoc (TSub.snoc TSub.dropTwo (.var 0)) (.var 1) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [e]
  refine (h.snoc (A := A) x).snoc ?_
  rw [Ty.sub_comp, TSub.shift_snoc]
  rw [← Ty.sub_comp]
  exact .var v 1

def TypedSubst.contract (a : IsType B Γ A) :
    TypedSubst B ((Γ.snoc A).snoc (A.sub TSub.shift)) (Γ.snoc A) (.ofRen Ren.contract) := by
  let w := Derivation.snoc a.regular.ctx a
  have e : (TSub.ofRen Ren.contract : TSub S n (m+2) (m+1)) =
      TSub.snoc Tm.var (.var 0) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]
  refine (TypedSubst.id w).snoc ?_
  rw [Ty.sub_id]
  exact .var w 0

end RSTT.Ordinary
