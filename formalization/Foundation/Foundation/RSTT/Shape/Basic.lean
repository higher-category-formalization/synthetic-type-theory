import Foundation.RSTT.Tope.Structural

/-!
# Shapes and inclusions

RS v5, §§2.1–2.2. A shape has one distinguished variable in its ambient
cube. All parameters of a product shape are accessed by projections from
that variable. An inclusion compares two predicates on the *same* cube.
-/
namespace RSTT

variable {S : Signature} {I J : Cube S} {T : Theory S}

/-- A shape over `I` consists of a tope in the singleton cube context. -/
structure Shape (I : Cube S) where
  pred : Tope S 1
  form : Form (CubeCtx.single I) pred

namespace Shape

def full (I : Cube S) : Shape I := ⟨.top, .top⟩
def empty (I : Cube S) : Shape I := ⟨.bot, .bot⟩

def inter (A B : Shape I) : Shape I :=
  ⟨.conj A.pred B.pred, .conj A.form B.form⟩

def union (A B : Shape I) : Shape I :=
  ⟨.disj A.pred B.pred, .disj A.form B.form⟩

variable {n m : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {s : Point S n}

/-- The tope obtained by substituting a point for the shape variable. -/
def atPoint (A : Shape I) (s : Point S n) : Tope S n :=
  A.pred.subst (fun _ => s)

theorem atPoint_form (A : Shape I) (hs : Typed Ξ s I) : Form Ξ (A.atPoint s) :=
  A.form.subst (.singleton hs)

theorem atPoint_subst (A : Shape I) (s : Point S n) (σ : PSub S n m) :
    (A.atPoint s).subst σ = A.atPoint (s.subst σ) :=
  A.pred.subst_comp _ _

@[simp] theorem atPoint_var (A : Shape I) : A.atPoint (.var (0 : Fin 1)) = A.pred := by
  have h : (fun _ : Fin 1 => Point.var (S := S) (0 : Fin 1)) = Point.var := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  unfold atPoint
  rw [h, Tope.subst_id]

/-- Inverse image along a point expression in one variable. -/
def preimage (A : Shape I) {t : Point S 1} (ht : Typed (CubeCtx.single J) t I) : Shape J :=
  ⟨A.atPoint t, A.atPoint_form ht⟩

def product (A : Shape I) (B : Shape J) : Shape (.prod I J) :=
  (A.preimage (J := .prod I J) (.fst (.var 0))).inter
    (B.preimage (J := .prod I J) (.snd (.var 0)))

/-- A proof of the single-hypothesis sequent used in Figure 4. -/
structure Inclusion (T : Theory S) (A B : Shape I) where
  proof : Deriv T (CubeCtx.single I) [A.pred] B.pred

variable {A B C : Shape I}

namespace Inclusion

def sequent (d : Inclusion T A B) : Sequent T (CubeCtx.single I) [A.pred] B.pred :=
  ⟨WF.single A.form, d.proof⟩

theorem entails (d : Inclusion T A B) : Entails T (CubeCtx.single I) [A.pred] B.pred :=
  ⟨d.sequent⟩

theorem nonempty_iff : Nonempty (Inclusion T A B) ↔ Entails T (CubeCtx.single I) [A.pred] B.pred :=
  ⟨fun d => d.elim entails, fun d => d.elim fun e => ⟨⟨e.proof⟩⟩⟩

def refl (A : Shape I) : Inclusion T A A := ⟨.hyp .here A.form⟩
def trans (d : Inclusion T A B) (e : Inclusion T B C) : Inclusion T A C :=
  ⟨e.proof.applyTo d.proof⟩

def ofEmpty (A : Shape I) : Inclusion T (empty I) A := ⟨.absurd (.hyp .here .bot) A.form⟩
def toFull (A : Shape I) : Inclusion T A (full I) := ⟨.truth⟩

def interLeft (A B : Shape I) : Inclusion T (A.inter B) A :=
  ⟨.left (.hyp .here (A.inter B).form)⟩

def interRight (A B : Shape I) : Inclusion T (A.inter B) B :=
  ⟨.right (.hyp .here (A.inter B).form)⟩

def intoInter (d : Inclusion T C A) (e : Inclusion T C B) : Inclusion T C (A.inter B) :=
  ⟨.conj d.proof e.proof⟩

def unionLeft (A B : Shape I) : Inclusion T A (A.union B) :=
  ⟨.inl (.hyp .here A.form) B.form⟩

def unionRight (A B : Shape I) : Inclusion T B (A.union B) :=
  ⟨.inr A.form (.hyp .here B.form)⟩

def fromUnion (d : Inclusion T A C) (e : Inclusion T B C) : Inclusion T (A.union B) C :=
  ⟨.casesOr (.hyp .here (A.union B).form)
    (d.proof.applyTo (.hyp .here A.form))
    (e.proof.applyTo (.hyp .here B.form))⟩

/-- The inclusion holds at any well-typed point in any cube context. -/
def atPoint (d : Inclusion T A B) (hs : Typed Ξ s I) :
    Deriv T Ξ [A.atPoint s] (B.atPoint s) :=
  d.proof.subst (.singleton hs)

def preimage (d : Inclusion T A B) {t : Point S 1} (ht : Typed (CubeCtx.single J) t I) :
    Inclusion T (A.preimage ht) (B.preimage ht) :=
  ⟨d.atPoint ht⟩

/-- Discharge membership in the smaller shape in the ambient context.
This is the side condition needed to restrict an extension to its boundary. -/
def apply (d : Inclusion T A B) (hs : Typed Ξ s I) (h : Deriv T Ξ Φ (A.atPoint s)) :
    Deriv T Ξ Φ (B.atPoint s) :=
  (d.atPoint hs).applyTo h

end Inclusion

/-- Mutual inclusion preserves both derivations without identifying raw predicates. -/
structure Same (T : Theory S) (A B : Shape I) where
  forward : Inclusion T A B
  backward : Inclusion T B A

namespace Same

def refl (A : Shape I) : Same T A A := ⟨.refl A, .refl A⟩
def symm (d : Same T A B) : Same T B A := ⟨d.backward, d.forward⟩
def trans (d : Same T A B) (e : Same T B C) : Same T A C :=
  ⟨d.forward.trans e.forward, e.backward.trans d.backward⟩

end Same
end Shape
end RSTT
