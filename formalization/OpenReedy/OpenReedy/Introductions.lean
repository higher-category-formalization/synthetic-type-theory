import OpenReedy.Separation
import OpenReedy.Names

/-!
# Determinacy at introductions

Present both readings as sections of the same tagged family. Inversion
recovers the body of each introduction in that family. The child
comparisons therefore need no guesses about missing type annotations.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
open Descent Descent.Access
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {a : Tm sig n m} {v w : Elem X}

theorem zeroPath_type (v : Elem X) :
    (zeroPath v).type = v.type.identity ⟨v.point,rfl⟩ ⟨v.point,rfl⟩ :=
  congrArg (Tagged.Ty.mk (.identity v.tag))
    (congrArg (fun f => Hom.comp f v.point) (paths v.d).factors)

namespace Eval

variable (h : WF B.cube B.faces)
include h

theorem reflUnique (x : Eval (@t) e (.refl a) v) (y : Eval (@t) e (.refl a) w)
    (p : v.type = w.type) (d : Determined (@t) (close a)) : v = w := by
  cases x with
  | refl x =>
    cases y with
    | refl y =>
      rw [zeroPath_type,zeroPath_type] at p
      exact congrArg zeroPath (d h rfl x y (Tagged.Ty.identity_inj p).1)

theorem lamUnique {b : Tm sig n (m+1)}
    (x : Eval (@t) e (.lam b) v) (y : Eval (@t) e (.lam b) w)
    (p : v.type = w.type) (d : Determined (@t) (close b)) : v = w := by
  cases x with
  | @lam _ _ _ _ _ T Z _ s x =>
    have q := p.symm.trans ((T.pi Z).elem_type (Split.lam s))
    let f := w.asValue q
    have k : (T.pi Z).elem f = w := w.recover q
    rw [← k] at y ⊢
    have r := Determined.values d h rfl x y.invertLam
    rw [r,piEta]

theorem pairUnique {b : Tm sig n m}
    (x : Eval (@t) e (.pair a b) v) (y : Eval (@t) e (.pair a b) w)
    (p : v.type = w.type) (l : Determined (@t) (close a)) (r : Determined (@t) (close b)) :
    v = w := by
  cases x with
  | @pair _ _ _ _ _ T Z _ _ s u x z =>
    have q := p.symm.trans ((T.sigma Z).elem_type (tuple (b := Z.name) s u))
    let f := w.asValue q
    have k : (T.sigma Z).elem f = w := w.recover q
    rw [← k] at y ⊢
    obtain ⟨y₁,y₂⟩ := y.invertPair
    have k₁ := Determined.values l h rfl x y₁
    subst s
    have k₂ := Determined.values r h rfl z y₂
    rw [k₂,sumEta]

theorem extUnique {I : Cube sig} {ψ : Shape I} {b : Tm sig (n+1) m}
    (x : Eval (@t) e (.extLam ψ b) v) (y : Eval (@t) e (.extLam ψ b) w)
    (p : v.type = w.type) (d : Determined (@t) (close b)) : v = w := by
  cases x with
  | @extLam _ _ _ _ _ _ _ _ i T c _ v x =>
    have q := p.symm.trans ((Tagged.Ty.extension i T c).elem_type (Extension.abstractBody v))
    let f := w.asValue q
    have k : (Tagged.Ty.extension i T c).elem f = w := w.recover q
    rw [← k] at y ⊢
    have r := Determined.values d (BaseMap.enter (B := B) h ψ).wf rfl x y.invertExt.2.2
    apply congrArg (Tagged.Ty.extension i T c).elem
    apply Sec.ext
    change curry v.sectionOn.map = f.map
    rw [r]
    exact curry_uncurry _

theorem introUnique (x : Eval (@t) e a v) (y : Eval (@t) e a w) (p : v.type = w.type)
    (d : ∀ {z}, Child (close a) z → Determined (@t) z)
    (r : ¬Rigid a) (s : ∀ {k}, ¬Spine B k a) : v = w := by
  have u := x.status
  generalize v.tag = z at u
  cases u with
  | rigid i => exact (r i).elim
  | blocked i => exact (s i).elim
  | refl => exact reflUnique h x y p (d .refl)
  | lam => exact lamUnique h x y p (d (lamChild _))
  | pair => exact pairUnique h x y p (d .pairL) (d .pairR)
  | ext => exact extUnique h x y p (d (pointChild _ _))

end Eval
end
end RSTT.Simplicial.Split.Open
