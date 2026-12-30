import Foundation.RSTT.Simplicial.Covariant.Representable
import Foundation.RSTT.Simplicial.Covariant.Naturality

/-! RS 8.14. Any witness of covariance gives composition up to a path. -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

namespace Representable

def transport (S : Witness B Γ (isSegal A)) (c : Covariant B Γ A (outgoing A x))
    (U : Edge B Γ A x y f) (V : Edge B Γ A y z g) :
    Path B Γ (hom A x z) (action c.proof.term g f) (specialize S U V).term.fst.fst := by
  have a : HasType B Γ f (fiberAt (outgoing A x) y) := by
    rw [fiberAt, outgoing_inst]
    exact U.arrow
  have k := c.act V a
  rw [fiberAt, outgoing_inst] at k
  let H := Edge.mk U.src V.tgt k
  let t := fromOver S U V H (c.trans V a)
  exact (unique U V H t.typed (specialize S U V)).reverse

def atIdentity (S : Witness B Γ (isSegal A)) (c : Covariant B Γ A (outgoing A x))
    (U : Edge B Γ A x y f) :
    Path B Γ (hom A x y) (action c.proof.term f (identity x)) f :=
  (transport S c (idEdge U.src) U).concat (rightUnit S U)

end Representable
end RSTT.Simplicial.Segal
