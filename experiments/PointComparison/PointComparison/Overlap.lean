import Foundation.RSTT.Ordinary.Derived.Extension.ProductFamily
import Foundation.RSTT.Simplicial
import Foundation.RSTT.Models.Chain

/-!
# Local equality on an overlap

Check the ordinary-layer premises of the rec∨ constructions. Variables
such as ν can be neutral and their families can depend on the argument.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {F : Ty S (n+1) m} {a : Tm S (n+1) m}
  {s t : Point S n} {f : Tm S n m}

def applyMember (u : HasType B Γ f (.ext φ ψ F a))
    (hs : Typed B.cube s I) (p : Holds B (ψ.atPoint s)) :
    HasType B Γ (.eval f s) (F.ps (.single s)) :=
  .evalAt u hs p (u.regular.out.openExt.family.atMember hs p)

def localEval (u : HasType B Γ f (.ext φ ψ F a))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) := by
  have h := Derivation.pointOn hs ht p q e u.openSection
  simp only [Ctx.ps_comp, Tm.openSection, Tm.ps, Tm.ps_comp,
    PSub.weaken_single, Ctx.ps_id, Tm.ps_id] at h
  exact h

def localFiber (d : IsType (B.over ψ) (Γ.ps .weaken) F)
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    TyEq B Γ (F.ps (.single s)) (F.ps (.single t)) := by
  have h := d.compareOn hs ht p q e
  rw [Ctx.ps_comp, PSub.weaken_single, Ctx.ps_id] at h
  exact h

end RSTT.Ordinary

namespace RSTT.Ordinary.Overlap
open Simplicial

variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m} {x y : Point sig n}
  {F : Ty sig (n+1) m} {a : Tm sig (n+1) m} {f : Tm sig n m}
  {φ : Shape (power 2)} {A : Ty sig n m}

def triangle (hx : Typed B.cube x interval) (hy : Typed B.cube y interval)
    (d : Holds B (le y x)) : Holds B ((simplex 2).atPoint (.pair x y)) :=
  ⟨d.context, .relCongr () (.symm (.betaSnd hx hy)) (.symm (.betaFst hx hy)) d.proof⟩

def coincide (hx : Typed B.cube x interval) (hy : Typed B.cube y interval)
    (d : Holds B (le y x)) (e : Holds B (le x y)) :
    Holds B (.eq (.pair x y) (.pair x x)) :=
  ⟨d.context, .pairCongr hx hy (.refl hx) (leAntisymm d.proof e.proof)⟩

/-- The agreement premise of RS 8.8, including the two potentially different fibers. -/
def diagonal (ν : HasType B Γ f (.ext φ (simplex 2) F a))
    (hx : Typed B.cube x interval) (hy : Typed B.cube y interval)
    (d : Holds B (le y x)) (e : Holds B (le x y)) :
    let p := Point.pair x y
    let q := Point.pair x x
    TyEq B Γ (F.ps (.single p)) (F.ps (.single q)) ×
    TmEq B Γ (.eval f p) (.eval f q) (F.ps (.single p)) :=
  let p := triangle hx hy d
  let q := triangle (B := B) hx hx ⟨d.context, leRefl hx⟩
  let r := coincide hx hy d e
  ⟨localFiber ν.regular.out.openExt.family (.pair hx hy) (.pair hx hx) p q r,
   localEval ν (.pair hx hy) (.pair hx hx) p q r⟩

def extend (x y : Point sig n) (f : Tm sig n m) : Tm sig n m :=
  .glue (le y x) (le x y) (.eval f (.pair x y)) (.eval f (.pair x x))

structure Pasting (B : Base theory n) (Γ : Ctx sig n m) (x y : Point sig n)
    (f : Tm sig n m) (A : Ty sig n m) where
  term : HasType B Γ (extend x y f) A
  left : TmEq (B.add (le y x)) Γ (extend x y f) (.eval f (.pair x y)) A
  right : TmEq (B.add (le x y)) Γ (extend x y f) (.eval f (.pair x x)) A

def Pasting.ofBranches (cover : Holds B (.disj (le y x) (le x y))) (c : IsType B Γ A)
    (l : HasType (B.add (le y x)) Γ (.eval f (.pair x y)) A)
    (r : HasType (B.add (le x y)) Γ (.eval f (.pair x x)) A)
    (e : TmEq (B.add (.conj (le y x) (le x y))) Γ
      (.eval f (.pair x y)) (.eval f (.pair x x)) A) : Pasting B Γ x y f A :=
  ⟨.glue cover c l r e, .displayedLeft cover c l r e, .displayedRight cover c l r e⟩

/-- With a square family A and its two branch conversions, actually glue
the branches. In 8.8 those conversions involve the separately constructed c. -/
def paste (ν : HasType B Γ f (.ext φ (simplex 2) F a)) (c : IsType B Γ A)
    (hx : Typed B.cube x interval) (hy : Typed B.cube y interval)
    (l : TyEq (B.add (le y x)) Γ (F.ps (.single (.pair x y))) A)
    (r : TyEq (B.add (le x y)) Γ (F.ps (.single (.pair x x))) A) :
    Pasting B Γ x y f A := by
  let u := ν.regular.ctx.wf
  let p := leForm hy hx
  let q := leForm hx hy
  let k := u.cons (Form.conj p q)
  let h := bySlot (T := theory) k .here
  let d : Holds (B.add (.conj (le y x) (le x y))) (le y x) := ⟨k, h.proof.left⟩
  let e : Holds (B.add (.conj (le y x) (le x y))) (le x y) := ⟨k, h.proof.right⟩
  refine .ofBranches ⟨u, leTotal hy hx⟩ c (.conv ?_ l) (.conv ?_ r) ?_
  · exact applyMember (ν.addHyp ν.regular.ctx p) (.pair hx hy)
      (triangle (B := B.add (le y x)) hx hy (bySlot (u.cons p) .here))
  · exact applyMember (ν.addHyp ν.regular.ctx q) (.pair hx hx)
      (triangle (B := B.add (le x y)) hx hx ⟨u.cons q, leRefl hx⟩)
  · have v := (diagonal (ν.addHyp ν.regular.ctx (.conj p q)) hx hy d e).2
    refine .eqConv v (l.changeFaces k ?_)
    intro t i
    cases i with
    | here => exact d
    | there j => exact bySlot k (.there j)

/-- Constant codomain specialization with no branch conversions as input. -/
def square (ν : HasType B Γ f (.ext φ (simplex 2) (A.ps .weaken) a))
    (c : IsType B Γ A) (hx : Typed B.cube x interval) (hy : Typed B.cube y interval) :
    Pasting B Γ x y f A := by
  refine paste ν c hx hy ?_ ?_ <;> rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id]
  · exact .tyRefl (c.addHyp c.regular.ctx (leForm hy hx))
  · exact .tyRefl (c.addHyp c.regular.ctx (leForm hx hy))

def along (P : Ty sig n (m+1)) (f : Tm sig n m) : Ty sig (n+1) m :=
  (P.ps .weaken).sub (TSub.one f.openSection)

theorem along_at (P : Ty sig n (m+1)) (f : Tm sig n m) (t : Point sig n) :
    (along P f).ps (.single t) = P.sub (TSub.one (.eval f t)) := by
  simp only [along, Ty.mixed, TSub.ps_one, Ty.ps_comp, Tm.openSection, Tm.ps,
    Tm.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id]
  rfl

/-- The dependent pasting of RS 8.8, at arbitrary coordinates. Construct c
from the base triangle and derive both branch conversions for ν over c. -/
def dependent {P : Ty sig n (m+1)} {χ : Shape (power 2)}
    {g : Tm sig n m} {b : Tm sig (n+1) m}
    (comp : HasType B Γ f (.ext φ (simplex 2) (A.ps .weaken) a))
    (family : IsType B (Γ.snoc A) P)
    (ν : HasType B Γ g (.ext χ (simplex 2) (along P f) b))
    (hx : Typed B.cube x interval) (hy : Typed B.cube y interval) :
    Pasting B Γ x y g (P.sub (TSub.one (extend x y f))) := by
  let c := square comp family.regular.ctx.openCtx.2 hx hy
  refine paste ν (family.instantiate comp.regular.ctx c.term) hx hy ?_ ?_ <;> rw [along_at]
  · exact (family.addHyp family.regular.ctx (leForm hy hx)).fiberEq (.sym c.left)
  · exact (family.addHyp family.regular.ctx (leForm hx hy)).fiberEq (.sym c.right)

end RSTT.Ordinary.Overlap
