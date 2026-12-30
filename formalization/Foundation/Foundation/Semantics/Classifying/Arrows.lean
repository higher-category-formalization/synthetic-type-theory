import Foundation.Semantics.Classifying.Points

/-!
# The total context category

An arrow can change the point context, face assumptions and ordinary
variables at once. The ordinary components are compared in the left
fibers. The proof that this defines a category uses dependent context
conversion in both directions.
-/
namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Language S}

structure Context (T : Language S) where
  n : Nat
  m : Nat
  base : Base T n
  tel : Ctx S n m
  wf : WFContext base tel

structure Arrow (Δ Γ : Context T) where
  map : Subst S Γ.n Γ.m Δ.n Δ.m
  ok : map.Typed Γ.base Γ.tel Δ.base Δ.tel

variable {Γ Δ Θ Ξ : Context T} {z : Judgment S Γ.n Γ.m}
  {A : Ty S Γ.n Γ.m} {a : Tm S Γ.n Γ.m}

namespace Arrow

def identity (Γ : Context T) : Arrow Γ Γ := ⟨.id, .id Γ.wf⟩

def comp (f : Arrow Δ Γ) (g : Arrow Θ Δ) : Arrow Θ Γ :=
  ⟨f.map.comp g.map, f.ok.comp g.ok⟩

def ty (f : Arrow Δ Γ) (A : Ty S Γ.n Γ.m) := (A.ps f.map.points).sub f.map.terms
def tm (f : Arrow Δ Γ) (a : Tm S Γ.n Γ.m) := (a.ps f.map.points).sub f.map.terms

@[simp] theorem ty_id (A : Ty S Γ.n Γ.m) : (identity Γ).ty A = A := by
  simp only [ty, identity, Subst.id, Ty.ps_id, Ty.sub_id]

@[simp] theorem tm_id (a : Tm S Γ.n Γ.m) : (identity Γ).tm a = a := by
  simp only [tm, identity, Subst.id, Tm.ps_id, Tm.sub_id]

theorem ty_comp (f : Arrow Δ Γ) (g : Arrow Θ Δ) (A : Ty S Γ.n Γ.m) :
    (f.comp g).ty A = g.ty (f.ty A) := by
  simp only [ty, comp, Subst.comp, Ty.mixed, Ty.ps_comp, Ty.sub_comp]

theorem tm_comp (f : Arrow Δ Γ) (g : Arrow Θ Δ) (a : Tm S Γ.n Γ.m) :
    (f.comp g).tm a = g.tm (f.tm a) := by
  simp only [tm, comp, Subst.comp, Tm.mixed, Tm.ps_comp, Tm.sub_comp]

def typing (f : Arrow Δ Γ) (i : Fin Γ.m) :
    HasType Δ.base Δ.tel (f.map.terms i) (f.ty (Γ.tel.lookup i)) := by
  have h := f.ok.terms.vars i
  rw [Ctx.lookup_ps] at h
  exact h

structure Agree (f g : Arrow Δ Γ) where
  points : BaseEq Γ.base Δ.base f.map.points g.map.points
  vars : ∀ i, TmEq Δ.base Δ.tel (f.map.terms i) (g.map.terms i) (f.ty (Γ.tel.lookup i))

variable {f g h : Arrow Δ Γ} {u v : Arrow Θ Δ}

namespace Agree

def refl (f : Arrow Δ Γ) : Agree f f :=
  ⟨.refl f.ok.base, fun i => .refl (f.typing i)⟩

/-- The right tuple is also typed in the left telescope. -/
def related (r : Agree f g) :
    Related Δ.base (Γ.tel.ps f.map.points) Δ.base Δ.tel f.map.terms g.map.terms where
  faces := .id Δ.wf
  left := f.ok.terms
  right := by
    have c := (r.points.action.ctx Γ.wf).symm.fit.comp g.ok.terms
    exact c
  vars i := by
    rw [Ctx.lookup_ps]
    exact r.vars i

def types (r : Agree f g) (d : IsType Γ.base Γ.tel A) :
    TyEq Δ.base Δ.tel (f.ty A) (g.ty A) :=
  .tyTrans ((d.rebase f.ok.base).typeCongr r.related)
    ((r.points.action.ty d).replace r.related.right)

def terms (r : Agree f g) (d : HasType Γ.base Γ.tel a A) :
    TmEq Δ.base Δ.tel (f.tm a) (g.tm a) (f.ty A) :=
  .trans ((d.rebase f.ok.base).termCongr r.related)
    (.eqConv ((r.points.action.tm d).replace r.related.right)
      (.tySym ((d.regular.out.rebase f.ok.base).typeCongr r.related)))

def symm (r : Agree f g) : Agree g f :=
  ⟨r.points.symm, fun i => .eqConv (.sym (r.vars i)) (r.types (Derivation.var Γ.wf i).regular.out)⟩

def trans (r : Agree f g) (s : Agree g h) : Agree f h :=
  ⟨r.points.trans s.points, fun i =>
    .trans (r.vars i) (.eqConv (s.vars i) (.tySym (r.types (Derivation.var Γ.wf i).regular.out)))⟩

def comp (r : Agree f g) (s : Agree u v) : Agree (f.comp u) (g.comp v) where
  points := r.points.comp s.points
  vars i := by
    rw [ty_comp]
    exact .trans (s.terms (f.typing i)) (.eqConv ((r.vars i).reindex v.ok)
      (.tySym (s.types (f.typing i).regular.out)))

def of_map (h : f.map = g.map) : Agree f g := by
  obtain ⟨x,p⟩ := f
  obtain ⟨y,q⟩ := g
  cases h
  exact ⟨.refl p.base, fun i => .refl (typing ⟨x,p⟩ i)⟩

end Agree

instance setoid (Δ Γ : Context T) : Setoid (Arrow Δ Γ) where
  r f g := Nonempty (Agree f g)
  iseqv := ⟨fun f => ⟨.refl f⟩, fun r => r.elim fun e => ⟨e.symm⟩,
    fun r s => r.elim (fun a => s.elim fun b => ⟨a.trans b⟩)⟩

end Arrow

local notation "⟦" t "⟧" => Quotient.mk _ t

abbrev Hom (Δ Γ : Context T) := Quotient (Arrow.setoid Δ Γ)

def identity (Γ : Context T) : Hom Γ Γ := ⟦Arrow.identity Γ⟧

def comp (f : Hom Δ Γ) (g : Hom Θ Δ) : Hom Θ Γ :=
  Quotient.liftOn₂ f g (fun x y => ⟦x.comp y⟧) (by
    intro _ _ _ _ r s
    exact Quotient.sound (r.elim fun a => s.elim fun b => ⟨a.comp b⟩))

theorem id_comp (f : Hom Δ Γ) : comp (identity Γ) f = f := by
  induction f using Quotient.inductionOn with
  | _ f => exact Quotient.sound ⟨Arrow.Agree.of_map (Subst.id_comp f.map)⟩

theorem comp_id (f : Hom Δ Γ) : comp f (identity Δ) = f := by
  induction f using Quotient.inductionOn with
  | _ f => exact Quotient.sound ⟨Arrow.Agree.of_map (Subst.comp_id f.map)⟩

theorem assoc (f : Hom Δ Γ) (g : Hom Θ Δ) (h : Hom Ξ Θ) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using Quotient.inductionOn with
  | _ f =>
  induction g using Quotient.inductionOn with
  | _ g =>
  induction h using Quotient.inductionOn with
  | _ h => exact Quotient.sound ⟨Arrow.Agree.of_map (Subst.assoc f.map g.map h.map)⟩

def empty (T : Language S) : Context T := ⟨0, 0, ⟨Fin.elim0, []⟩, .nil, .nil (by intro p i; cases i)⟩

def dropArrow (Γ : Context T) : Arrow Γ (empty T) :=
  ⟨⟨Fin.elim0, Fin.elim0⟩, ⟨⟨fun i => Fin.elim0 i, Γ.wf.wf, by intro p i; cases i⟩,
    ⟨Γ.wf, fun i => Fin.elim0 i⟩⟩⟩

def drop (Γ : Context T) : Hom Γ (empty T) := ⟦dropArrow Γ⟧

theorem drop_unique (f : Hom Γ (empty T)) : f = drop Γ := by
  induction f using Quotient.inductionOn with
  | _ f =>
    refine Quotient.sound ⟨Arrow.Agree.of_map ?_⟩
    obtain ⟨⟨ρ, σ⟩, _⟩ := f
    change Subst.mk ρ σ = Subst.mk Fin.elim0 Fin.elim0
    congr 1 <;> funext i <;> exact Fin.elim0 i

end RSTT.Classifying
