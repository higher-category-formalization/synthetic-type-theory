import Foundation.RSTT.Ordinary.Tuples

/-!
# Context extension by a dependent pair

The substitutions pack and split compare Γ,z:Σ A P and Γ,x:A,y:P.
Neither composite is the identity as raw syntax. The two Related
witnesses below use the object theory's Σ-η and projection β rules.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

namespace TSub

/-- Replace a pair variable by the pair of the two newest variables. -/
def pack : TSub S n (m+1) (m+2) := snoc dropTwo (.pair (.var 1) (.var 0))

/-- Replace the two newest variables by the projections of a pair. -/
def split : TSub S n (m+2) (m+1) :=
  snoc (snoc shift (.fst (.var 0))) (.snd (.var 0))

theorem snoc_zero : snoc (shift : TSub S n m (m+1)) (.var 0) = Tm.var := by
  funext i
  cases i using Fin.cases <;> rfl

theorem snoc_one : snoc (dropTwo : TSub S n m (m+2)) (.var 1) = shift := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pack_two (a b : Tm S n m) : comp pack (two a b) = one (.pair a b) := by
  funext i
  cases i using Fin.cases <;> rfl

end TSub

namespace Derivation

def fieldsCtx (s : IsType B Γ (.sigma A P)) : WFContext B ((Γ.snoc A).snoc P) :=
  .snoc (.snoc s.regular.ctx s.openSigma.1) s.openSigma.2

def pairCtx (s : IsType B Γ (.sigma A P)) : WFContext B (Γ.snoc (.sigma A P)) :=
  .snoc s.regular.ctx s

def pairFields (s : IsType B Γ (.sigma A P)) :
    HasType B ((Γ.snoc A).snoc P) (.pair (.var 1) (.var 0)) ((Ty.sigma A P).sub TSub.dropTwo) := by
  let w := s.fieldsCtx
  have x := Derivation.var w 1
  change HasType _ _ _ ((A.sub TSub.shift).sub TSub.shift) at x
  rw [Ty.sub_comp] at x
  let h := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  have p := s.openSigma.2.replace (h.lift (.snoc w x.regular.out) (.tyRefl x.regular.out))
  refine .pair x.regular.out p x ?_
  change HasType _ _ _ ((P.sub (TSub.lift TSub.dropTwo)).sub (TSub.one (.var 1)))
  rw [Ty.sub_comp, TSub.lift_one_arg, TSub.snoc_one]
  exact .var w 0

def packSub (s : IsType B Γ (.sigma A P)) :
    TypedSubst B (Γ.snoc (.sigma A P)) ((Γ.snoc A).snoc P) TSub.pack :=
  let w := s.fieldsCtx
  ((TypedSubst.shift w.openCtx.1).comp (.shift w)).snoc s.pairFields

def splitSub (s : IsType B Γ (.sigma A P)) :
    TypedSubst B ((Γ.snoc A).snoc P) (Γ.snoc (.sigma A P)) TSub.split := by
  let w := s.pairCtx
  let z := Derivation.var w 0
  refine ((TypedSubst.shift w).snoc (A := A) (.fst z)).snoc ?_
  have t := Derivation.snd z
  change HasType _ _ _ ((P.sub (TSub.lift TSub.shift)).sub (TSub.one (.fst (.var 0)))) at t
  rw [Ty.sub_comp, TSub.lift_one_arg] at t
  exact t

def pairRoundTrip (s : IsType B Γ (.sigma A P)) :
    Related B (Γ.snoc (.sigma A P)) B (Γ.snoc (.sigma A P))
      Tm.var (TSub.comp TSub.pack TSub.split) := by
  let w := s.pairCtx
  have t := (Related.refl (TypedSubst.shift w)).snoc s (.sigmaEta (.var w 0))
  rw [TSub.snoc_zero] at t
  have e : TSub.comp (TSub.pack (S := S) (n := n) (m := m)) TSub.split =
      TSub.snoc TSub.shift (.pair (.fst (.var 0)) (.snd (.var 0))) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]
  exact t

def fieldsRoundTrip (s : IsType B Γ (.sigma A P)) :
    Related B ((Γ.snoc A).snoc P) B ((Γ.snoc A).snoc P)
      Tm.var (TSub.comp TSub.split TSub.pack) := by
  let w := s.fieldsCtx
  let h := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  have x : HasType B ((Γ.snoc A).snoc P) (.var 1) (A.sub TSub.dropTwo) := by
    unfold TSub.dropTwo
    rw [← Ty.sub_comp]
    exact .var w 1
  have p := s.openSigma.2.replace (h.lift (.snoc w x.regular.out) (.tyRefl x.regular.out))
  have y : HasType B ((Γ.snoc A).snoc P) (.var 0)
      ((P.sub (TSub.lift TSub.dropTwo)).sub (TSub.one (.var 1))) := by
    rw [Ty.sub_comp, TSub.lift_one_arg, TSub.snoc_one]
    exact .var w 0
  have first := (Related.refl h).snoc s.openSigma.1 (.sym (.fstBeta x.regular.out p x y))
  have second := Derivation.sndBetaOf p x y
  simp only [Ty.sub_comp, TSub.lift_one_arg] at second
  have both := first.snoc s.openSigma.2 (.sym second)
  change Related _ _ _ _ (TSub.snoc (TSub.snoc TSub.dropTwo (.var 1)) (.var 0)) _ at both
  rw [TSub.snoc_one, TSub.snoc_zero] at both
  have e : TSub.comp (TSub.split (S := S) (n := n) (m := m)) TSub.pack =
      TSub.snoc (TSub.snoc TSub.dropTwo (.fst (.pair (.var 1) (.var 0))))
        (.snd (.pair (.var 1) (.var 0))) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [e]
  exact both

variable {C : Ty S n (m+1)} {d : Tm S n (m+2)} {z : Tm S n m}

/-- Reindex a motive first at the generic pair, then at its projections. -/
def pairMotive (c : IsType B (Γ.snoc (.sigma A P)) C) :
    TyEq B (Γ.snoc (.sigma A P)) C ((C.sub TSub.pack).sub TSub.split) := by
  have t := c.typeCongr c.regular.ctx.openCtx.2.pairRoundTrip
  rw [Ty.sub_id, ← Ty.sub_comp] at t
  exact t

/-- Eliminate a variable pair by the two projections. Σ-η converts
the resulting type C[(z.1,z.2)] back to C[z]. -/
def splitBody (c : IsType B (Γ.snoc (.sigma A P)) C)
    (body : HasType B ((Γ.snoc A).snoc P) d (C.sub TSub.pack)) :
    HasType B (Γ.snoc (.sigma A P)) (d.sub TSub.split) C :=
  .conv (body.replace c.regular.ctx.openCtx.2.splitSub) (.tySym c.pairMotive)

/-- Computation on the two generic fields. -/
def splitBodyBeta (c : IsType B (Γ.snoc (.sigma A P)) C)
    (body : HasType B ((Γ.snoc A).snoc P) d (C.sub TSub.pack)) :
    TmEq B ((Γ.snoc A).snoc P) ((d.sub TSub.split).sub TSub.pack) d (C.sub TSub.pack) := by
  have e := body.termCongr c.regular.ctx.openCtx.2.fieldsRoundTrip
  rw [Tm.sub_id, Ty.sub_id, ← Tm.sub_comp] at e
  exact .sym e

end Derivation

/-- The derived eliminator evaluates its branch at the two projections. -/
def Tm.sigmaElim (d : Tm S n (m+2)) (z : Tm S n m) : Tm S n m :=
  (d.sub TSub.split).sub (TSub.one z)

namespace Derivation

variable {C : Ty S n (m+1)} {d : Tm S n (m+2)} {z : Tm S n m}

def sigmaElim (c : IsType B (Γ.snoc (.sigma A P)) C)
    (body : HasType B ((Γ.snoc A).snoc P) d (C.sub TSub.pack))
    (w : HasType B Γ z (.sigma A P)) :
    HasType B Γ (d.sigmaElim z) (C.sub (TSub.one z)) :=
  (c.splitBody body).replace (.one w.regular.ctx w)

def sigmaElimBeta (c : IsType B (Γ.snoc (.sigma A P)) C)
    (body : HasType B ((Γ.snoc A).snoc P) d (C.sub TSub.pack))
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TmEq B Γ (d.sigmaElim (.pair a b)) (d.sub (TSub.two a b))
      (C.sub (TSub.one (.pair a b))) := by
  have e := (c.splitBodyBeta body).replaceEq (.two x y)
  rw [Tm.sub_comp _ TSub.pack, Ty.sub_comp, TSub.pack_two] at e
  exact e

end Derivation

end RSTT.Ordinary
