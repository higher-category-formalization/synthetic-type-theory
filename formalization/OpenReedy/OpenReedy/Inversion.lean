import OpenReedy.Graph
import TaggedFamilies.Inversion

/-!
# Semantic inversion of introductions

The introduction syntax omits some of the data used in its semantic rule.
A tagged result fixes the domain and family, including the implicit
boundary of a shape abstraction. These lemmas do not assume functionality
of the evaluation graph.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}

theorem elem_family {T Z : FamilyAt X} {s : T.Value} {r : Z.Value}
    (h : T.elem s = Z.elem r) : T = Z :=
  (T.elem_type s).symm.trans ((congrArg Elem.type h).trans (Z.elem_type r))

theorem extension_shapes {I J : Cube sig} {φ ψ : Shape I} {χ ω : Shape J}
    {i : Shape.Inclusion theory φ ψ} {j : Shape.Inclusion theory χ ω}
    {T : FamilyAt (prod X (geo ψ))} {Z : FamilyAt (prod X (geo ω))}
    {b : (T.pull (Families.base X (embed i))).Value}
    {c : (Z.pull (Families.base X (embed j))).Value}
    (h : Tagged.Ty.extension i T b = Tagged.Ty.extension j Z c) :
    I = J ∧ HEq φ χ ∧ HEq ψ ω := by
  have k : Tagged.Tag.ext φ ψ T.tag ⟨i⟩ = Tagged.Tag.ext χ ω Z.tag ⟨j⟩ :=
    (Tagged.Ty.mk.inj h).1
  have p := Tagged.Tag.ext.inj k
  exact ⟨p.1,p.2.1,p.2.2.1⟩

namespace Eval

variable {T : FamilyAt X} {Z : FamilyAt T.total}

theorem invertLam {f : (T.pi Z).Value} {x}
    (u : Eval (@t) e (.lam x) ((T.pi Z).elem f)) :
    Eval (@t) (e.extend T) x (Z.elem (applyAt Z.name f)) := by
  generalize h : (T.pi Z).elem f = v at u
  cases u with
  | lam b =>
    obtain ⟨rfl,k⟩ := Tagged.Ty.pi_inj (elem_family h)
    obtain rfl := eq_of_heq k
    rw [Tagged.Ty.elem_inj h,piBeta]
    exact b

theorem invertPair {z : (T.sigma Z).Value} {x y}
    (u : Eval (@t) e (.pair x y) ((T.sigma Z).elem z)) :
    Eval (@t) e x (T.elem (first (b := Z.name) z)) ∧
    Eval (@t) e y ((Z.pull (graph (first (b := Z.name) z))).elem (second (b := Z.name) z)) := by
  generalize h : (T.sigma Z).elem z = v at u
  cases u with
  | pair a b =>
    obtain ⟨rfl,k⟩ := Tagged.Ty.sigma_inj (elem_family h)
    obtain rfl := eq_of_heq k
    rw [Tagged.Ty.elem_inj h]
    exact ⟨a,b⟩

theorem invertExt {I J : Cube sig} {φ ψ : Shape I} {ω : Shape J}
    {i : Shape.Inclusion theory φ ψ} {T : FamilyAt (prod X (geo ψ))}
    {b : (T.pull (Families.base X (embed i))).Value}
    {f : (Tagged.Ty.extension i T b).Value} {x}
    (u : Eval (@t) e (.extLam ω x) ((Tagged.Ty.extension i T b).elem f)) :
    I = J ∧ HEq ψ ω ∧ Eval (@t) (e.over ψ) x (T.elem
      (Extension.openBody (p := T.d.p) (i := embed i) (a := T.name) (b := b) f).sectionOn) := by
  generalize h : (Tagged.Ty.extension i T b).elem f = v at u
  cases u with
  | extLam j v a =>
    have k := elem_family h
    obtain ⟨rfl,l,r⟩ := extension_shapes k
    obtain rfl := eq_of_heq l
    obtain rfl := eq_of_heq r
    obtain ⟨rfl,s⟩ := Tagged.Ty.extension_inj k
    obtain rfl := eq_of_heq s
    refine ⟨rfl,HEq.rfl,?_⟩
    rw [Tagged.Ty.elem_inj h,Extension.beta]
    exact a

end Eval
end
end RSTT.Simplicial.Split.Open
