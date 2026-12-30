import OpenReedy.Inversion
import OpenReedy.Moves
import Foundation.Semantics.Descent.Reduction

/-!
# Semantic reduction of exceptional spines

All reductions preserve the very same tagged element. In particular
we use only the graph's mixed substitution theorem here, not its
determinacy or untyped normalization.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}

namespace Eval

variable (S : Substitute (@t))
include S

theorem plug (w : WF B.cube B.faces) {T : FamilyAt X} {s : T.Value}
    {b : Tm sig n (m+1)} {a : Tm sig n m} {v : Elem T.total}
    (x : Eval (@t) (e.extend T) b v) (y : Eval (@t) e a (T.elem s)) :
    Eval (@t) e (b.sub (TSub.one a)) (v.pull (graph s)) := by
  have p : Goes (e.extend T) e Point.var (graph s) := ⟨.id w,rfl⟩
  have q : ∀ j, Eval (@t) e (TSub.one a j) (((e.extend T).vars j).pull (graph s)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact y
    | succ j => exact .var e j
  have r := S x p q
  rw [Tm.ps_id] at r
  exact r

theorem atMember {I : Cube sig} {ψ : Shape I} {s : Point sig n}
    (h : Typed B.cube s I) (d : Holds B (ψ.atPoint s)) {b : Tm sig (n+1) m} {v}
    (x : Eval (@t) (e.over ψ) b v) :
    Eval (@t) e (b.ps (.single s)) (v.pull (Families.pair (.id _) (point e.pts h d))) := by
  have p : Goes (e.over ψ) e (.single s) (Families.pair (.id _) (point e.pts h d)) := by
    refine ⟨.member h d,?_⟩
    apply Hom.ext
    intro k l z
    apply Subtype.ext
    funext j
    cases j using Fin.cases <;> rfl
  have r := S (σ := Tm.var) x p (fun j => .var e j)
  rw [Tm.sub_id] at r
  exact r

theorem release {p : Tope sig n} (h : Holds B p) {a : Tm sig n m} {v : Elem X}
    (x : Eval (@t) (e.faceAt p) a (v.pull (inc e.pts p))) : Eval (@t) e a v := by
  let f : Hom X (Geometry.face e.pts p) :=
    ⟨fun z => ⟨z,trueAt (e.pts.app z).2 h⟩,fun _ _ _ => rfl⟩
  have d : BaseMap (B.add p) B Point.var := by
    refine ⟨.id _,h.context,?_⟩
    intro q i
    rw [Tope.subst_id]
    cases i with
    | here => exact h
    | there j => exact bySlot h.context j
  have u : Goes (e.faceAt p) e Point.var f := ⟨d,rfl⟩
  have r := S (σ := Tm.var) x u (fun j => .var e j)
  rw [Tm.ps_id,Tm.sub_id] at r
  exact r

theorem step (w : WF B.cube B.faces) {a b : Tm sig n m} {v : Elem X}
    (x : Eval (@t) e a v) (d : Descent.Step B a b) : Eval (@t) e b v := by
  induction d generalizing v with
  | pi =>
    cases x with
    | app f y => exact plug S w f.invertLam y
  | fstPair =>
    cases x with
    | fst z => exact z.invertPair.1
  | sndPair =>
    cases x with
    | snd z => exact z.invertPair.2
  | ext =>
    cases x with
    | eval _ h d f => exact atMember S h d f.invertExt.2.2
  | left h =>
    cases x with
    | @glue _ _ _ _ _ _ _ _ _ T b l _ =>
      apply release S h
      rw [Tagged.Ty.elem_pull,b.betaL]
      exact l
  | right h =>
    cases x with
    | @glue _ _ _ _ _ _ _ _ _ T b _ r =>
      apply release S h
      rw [Tagged.Ty.elem_pull,b.betaR]
      exact r
  | app _ ih =>
    cases x with
    | app f y => exact .app (ih f) y
  | fst _ ih =>
    cases x with
    | fst z => exact .fst (ih z)
  | snd _ ih =>
    cases x with
    | snd z => exact .snd (ih z)
  | eval _ ih =>
    cases x with
    | eval i h d f => exact .eval i h d (ih f)

end Eval
end
end RSTT.Simplicial.Split.Open
