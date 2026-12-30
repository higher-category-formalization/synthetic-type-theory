import Foundation.RSTT.Shape.Basic

/-!
# Operations on shape inclusions

Inverse image acts by point substitution. The identity and composition
laws therefore hold on raw predicates. Monotonicity and preservation of
mutual inclusion use derivations in the chosen tope theory.
-/
namespace RSTT.Shape

variable {S : Signature} {T : Theory S} {I J K : Cube S}
  {A B C D : Shape I} {U V : Shape J}

private theorem of_pred_eq (h : A.pred = B.pred) : A = B := by
  cases A
  cases B
  cases h
  rfl

@[simp] theorem preimage_var (A : Shape I) : A.preimage (J := I) (.var 0) = A :=
  of_pred_eq A.atPoint_var

theorem preimage_preimage (A : Shape I) {s t : Point S 1}
    (hs : Typed (CubeCtx.single J) s I) (ht : Typed (CubeCtx.single K) t J) :
    (A.preimage hs).preimage ht = A.preimage (hs.subst (.singleton ht)) :=
  of_pred_eq (A.atPoint_subst s (fun _ => t))

namespace Inclusion

def union (d : Inclusion T A B) (e : Inclusion T C D) :
    Inclusion T (A.union C) (B.union D) :=
  fromUnion (d.trans (unionLeft B D)) (e.trans (unionRight B D))

def inter (d : Inclusion T A B) (e : Inclusion T C D) :
    Inclusion T (A.inter C) (B.inter D) :=
  intoInter ((interLeft A C).trans d) ((interRight A C).trans e)

def product (d : Inclusion T A B) (e : Inclusion T U V) :
    Inclusion T (A.product U) (B.product V) :=
  inter (d.preimage (J := .prod I J) (.fst (.var 0)))
    (e.preimage (J := .prod I J) (.snd (.var 0)))

end Inclusion

namespace Same

def preimage (d : Same T A B) {t : Point S 1} (ht : Typed (CubeCtx.single J) t I) :
    Same T (A.preimage ht) (B.preimage ht) :=
  ⟨d.forward.preimage ht, d.backward.preimage ht⟩

def union (d : Same T A B) (e : Same T C D) : Same T (A.union C) (B.union D) :=
  ⟨d.forward.union e.forward, d.backward.union e.backward⟩

def inter (d : Same T A B) (e : Same T C D) : Same T (A.inter C) (B.inter D) :=
  ⟨d.forward.inter e.forward, d.backward.inter e.backward⟩

def product (d : Same T A B) (e : Same T U V) : Same T (A.product U) (B.product V) :=
  ⟨d.forward.product e.forward, d.backward.product e.backward⟩

end Same
end RSTT.Shape
