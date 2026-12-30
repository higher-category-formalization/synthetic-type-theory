import OpenReedy.Criteria
import OpenReedy.Reduction

/-!
# Separation and computation at non-rigid spines

This comparison is internal to the semantic graph. There is no need to
recover a syntactic typing at a new environment or to normalize arbitrary
raw terms. At a cover the two readings restrict along the *same* face
inclusion, and each branch can then take its own computational step.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Tag Elem)
open Descent Descent.Access
universe u
noncomputable section

variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {v w : Elem X} {p q : Tope sig n}

/-- A tag suffices to rule out mismatched introduction and elimination
forms. The status argument never needs injectivity of an untagged display. -/
inductive Head (B : Stage n) : Tm sig n m → Tag.{u} → Prop where
  | rigid {z : Tag.{u}} : Rigid a → Head B a z
  | blocked {z : Tag.{u}} : Spine B k a → Head B a z
  | refl {z : Tag.{u}} : Head B (.refl a) (.identity z)
  | lam {z y : Tag.{u}} : Head B (.lam b) (.pi z y)
  | pair {z y : Tag.{u}} : Head B (.pair a b) (.sigma z y)
  | ext {I : Cube sig} {φ ψ : Shape I} {b : Tm sig (n+1) m}
      {t : Tag.{u}} {h} : Head B (.extLam ψ b) (.ext φ ψ t h)

variable {a : Tm sig n m}

namespace Head

variable {r s z : Tag.{u}} {f : Tm sig n m}

theorem app (x : Head B f (.pi r s)) : Head B (.app f a) z := by
  cases x with
  | rigid h => exact .rigid (.app h)
  | blocked h => exact .blocked (.app h)
  | lam => exact .blocked .pi

theorem fst (x : Head B a (.sigma r s)) : Head B (.fst a) z := by
  cases x with
  | rigid h => exact .rigid (.fst h)
  | blocked h => exact .blocked (.fst h)
  | pair => exact .blocked .fstPair

theorem snd (x : Head B a (.sigma r s)) : Head B (.snd a) z := by
  cases x with
  | rigid h => exact .rigid (.snd h)
  | blocked h => exact .blocked (.snd h)
  | pair => exact .blocked .sndPair

theorem eval {I : Cube sig} {φ ψ : Shape I} {h} {u : Point sig n}
    (x : Head B f (.ext φ ψ r h)) : Head B (.eval f u) z := by
  cases x with
  | rigid h => exact .rigid (.eval h)
  | blocked h => exact .blocked (.eval h)
  | ext => exact .blocked .ext

end Head

theorem Eval.status {a : Tm sig n m} {v : Elem X} (x : Eval (@t) e a v) :
    Head B a v.tag :=
  match x with
  | .var _ i => .rigid (.var i)
  | .unit _ => .rigid .unit
  | .elim .. => .rigid (.j _ _)
  | .refl .. => .refl
  | .lam .. => .lam
  | .pair .. => .pair
  | .extLam .. => .ext
  | .void _ h _ => .blocked (.abort h)
  | .glue b _ _ => .blocked (.glue b.cover)
  | .app f _ => Head.app (Eval.status f)
  | .fst z => Head.fst (Eval.status z)
  | .snd z => Head.snd (Eval.status z)
  | .eval _ _ _ f => Head.eval (Eval.status f)
termination_by structural x

theorem empty_elem (e : Env B m X) (h : Holds B .bot) (p : v.type = w.type) : v = w :=
  Tagged.Elem.ext (Tagged.Ty.mk.inj p).1
    (Geometry.empty_terms e.pts h v.forget w.forget (congrArg Tagged.Ty.forget p))

theorem separate_elem (e : Env B m X) (h : Holds B (.disj p q))
    (u : v.type = w.type)
    (l : v.pull (inc e.pts p) = w.pull (inc e.pts p))
    (r : v.pull (inc e.pts q) = w.pull (inc e.pts q)) : v = w :=
  Tagged.Elem.ext (Tagged.Ty.mk.inj u).1
    (Geometry.detect e.pts h v.forget w.forget (congrArg Tagged.Ty.forget u)
      (congrArg Tagged.Elem.forget l) (congrArg Tagged.Elem.forget r))

namespace Eval

variable (S : Substitute (@t))
include S

theorem facePull (h : WF B.cube B.faces) (f : Form B.cube p) (x : Eval (@t) e a v) :
    Eval (@t) (e.faceAt p) a (v.pull (inc e.pts p)) := by
  have b : BaseMap B (B.add p) Point.var := ⟨.id _,h.cons f,fun _ i => by
    rw [Tope.subst_id]
    exact bySlot (h.cons f) (.there i)⟩
  have q : Goes e (e.faceAt p) Point.var (inc e.pts p) := ⟨b,rfl⟩
  have r := S (σ := Tm.var) x q (fun i => .var _ i)
  rw [Tm.ps_id,Tm.sub_id] at r
  exact r

theorem blocked {k : Obstacle} (h : WF B.cube B.faces) (x : Eval (@t) e a v)
    (y : Eval (@t) e a w) (p : v.type = w.type)
    (d : ∀ {z}, Jump (close a) z → Determined (@t) z) (u : Spine B k a) : v = w := by
  have back {U : Stage n} {W : Double.{u}} {f : Env U m W}
      {r s : Elem W} {b} (h : WF U.cube U.faces) (i : Eval (@t) f a r)
      (j : Eval (@t) f a s) (q : r.type = s.type) (z : Step U a b) : r = s :=
    d (jump z) h rfl (i.step S h z) (j.step S h z) q
  cases k with
  | empty =>
    obtain ⟨g⟩ := u.empty
    exact empty_elem e g p
  | compute =>
    obtain ⟨_,r⟩ := u.compute
    exact back h x y p r
  | split =>
    obtain ⟨c,b,⟨g⟩,⟨_,l⟩,⟨_,r⟩⟩ := u.split
    apply separate_elem e g p
    · have a := leftForm g
      exact back (h.cons a) (x.facePull S h a) (y.facePull S h a)
        (congrArg (fun T => Tagged.Ty.pull T (inc e.pts c)) p) l
    · have a := rightForm g
      exact back (h.cons a) (x.facePull S h a) (y.facePull S h a)
        (congrArg (fun T => Tagged.Ty.pull T (inc e.pts b)) p) r

end Eval
end
end RSTT.Simplicial.Split.Open
