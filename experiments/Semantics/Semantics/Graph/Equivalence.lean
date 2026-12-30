import Semantics.Graph.Extensionality
import Semantics.Graph.Full
import Semantics.Graph.Triangle

/-!
# Semantic equivalences and their action on diagrams

An inverse for an interpreted function gives a realizer of the internal
isEquiv type in the small-demand model. For diagrams, transport both
inverse laws along the comparison with ordinary function spaces.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ δ : Store M G m}
  {A D : Ty S n m} {P Q : Ty S n (m+1)} {z : Judgment S n m}
  {a b c d : Tm S n m}

variable (ok : M.Models T) (w : Valid B Γ ρ γ γ)

/-- A specified inverse in the ambient language determines a semantic
proof of isEquiv. The choice of representatives is external. -/
def realizerOfInverse (s : IsType B Γ A) (t : IsType B Γ D)
    (f : HasType B Γ a (.arrow A D))
    (full : G.finiteOnly = false) (k : Inverse (read ok w s t f)) :
    {u // rel ρ γ (A.isEquiv D a) u u} := by
  let p := (formed ok w s).per
  let q := (formed ok w t).per
  let j := (formed ok w t).isolated full
  let proof : Obs M G := ground G.star
  let F : q.Carrier → Obs M G := fun z => pair (pair (rep (k.inv z)).val proof) proof
  refine ⟨table q F, (rel_equiv p).mpr ?_⟩
  intro y z r
  rw [table_beta q j _ y (q.ll r), table_beta q j _ z (q.rr r)]
  have e := (q.equal (hx := q.ll r) (hy := q.rr r)).mpr r
  rw [← e]
  let b := q.element (q.ll r)
  refine ⟨(rep (k.inv b)).property, ?_, ?_⟩
  · have rflClass := (congrArg (read ok w s t f) (rep_eq (k.inv b))).trans (k.right b)
    exact q.equal.mp rflClass
  · intro x hx hxy
    have eq : read ok w s t f (p.element hx) = b := Quotient.sound hxy
    exact p.equal.mp ((rep_eq (k.inv b)).trans
      ((congrArg k.inv eq).symm.trans (k.left (p.element hx))))

variable {J : Cube S} {D₁ : Shape I} {D₂ : Shape J}
  (t : IsType B Γ A) (f : HasType B Γ a (.arrow (.diagram D₁ A) (.diagram D₂ A)))

def actionInverse
    (k : Inverse (read ok w (Diagram.form D₁ t) (Diagram.form D₂ t) f)) :
    Inverse (action ok w t f) := by
  let h := formed ok w t
  refine ⟨fun y => unpack h D₁ (k.inv (pack h D₂ y)), ?_, ?_⟩
  · intro x
    unfold action
    rw [pack_unpack, k.left, unpack_pack]
  · intro y
    unfold action
    rw [pack_unpack, k.right, unpack_pack]

def inverseOfAction (k : Inverse (action ok w t f)) :
    Inverse (read ok w (Diagram.form D₁ t) (Diagram.form D₂ t) f) := by
  let h := formed ok w t
  refine ⟨fun y => pack h D₁ (k.inv (unpack h D₂ y)), ?_, ?_⟩
  · intro x
    have e := k.left (unpack h D₁ x)
    unfold action at e
    rw [pack_unpack] at e
    rw [e, pack_unpack]
  · intro y
    have e := k.right (unpack h D₂ y)
    unfold action at e
    have r := congrArg (pack h D₂) e
    rw [pack_unpack, pack_unpack] at r
    exact r

end
end RSTT.Semantics.Graph
