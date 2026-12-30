import RSTT

/-! Downstream checks of the four independent samples. Run with
`lake env lean Checks.lean` after `lake build` in experiments/. -/

namespace Proto.Binder

-- Term images already live in the target point scope.
structure Both (n m k l : Nat) where
  point : PS n k
  term : TS k m l

def Tm.both (t : Tm n m) (s : Both n m k l) : Tm k l :=
  (t.psub s.point).tsub s.term

def Both.thenSub (s : Both n m k l) (r : Both k l i j) : Both n m i j :=
  ⟨fun x => (s.point x).sub r.point, fun x => (s.term x).both r⟩

theorem Tm.both_comp (t : Tm n m) (s : Both n m k l) (r : Both k l i j) :
    (t.both s).both r = t.both (s.thenSub r) := by
  unfold both
  rw [psub_tsub, psub_comp, tsub_comp]
  rfl

end Proto.Binder

namespace Proto.Telescope

-- Check both projections of regularity independently of the primitive star
-- constructor, for the specific example Γ, x, y : F(x), z : G(x,y).
def afterCtx := (tail.sub (single (.var 1))).append baseCtx
def afterSub := under (single (.var (1 : Fin 2))) 2

example :
    let l : Tm 5 := .fst (.pair (.pair (.var 2) (.var 0)) (.var 1))
    let r : Tm 5 := .pair (.var 2) (.var 0)
    let B : Ty 5 := .prod .base (.family (.var 2) (.var 1))
    Typing afterCtx (l.sub afterSub) (B.sub afterSub) ×
      Typing afterCtx (r.sub afterSub) (B.sub afterSub) :=
  ⟨.fst (.pair (.pair (.var 3) (.var 0)) (.var 1)), .pair (.var 3) (.var 0)⟩

end Proto.Telescope

-- Execute the tree transformation on a closed instance.
open Proto.Derivation in
#guard ((D.sec (.var (0 : Fin 1))).subst (fun _ => .star) (fun _ => .star 0)).size == 2

#print axioms Proto.Binder.Tm.both_comp
#print axioms Proto.Derivation.D.regular
#print axioms Proto.Derivation.D.subst
#print axioms Proto.Telescope.under_slot
#print axioms Proto.Signature.Entails.sub
#print axioms Proto.Signature.Simplicial.total
#print axioms Proto.Signature.Simplicial.trans

namespace Proto.Integrated.Example

-- In step2 the old and new variables happen to have the same de Bruijn
-- index. Use the annotated w here so missing a substitution cannot pass.
def tagged (i : Fin m) : Tm 2 m := .ann (.var i) (.f s)
def out (p : Fin 2) : Tm 2 2 :=
  .ann (.c p (tagged 1)) (.g p (tagged 1))

def taggedStep : EqD face (base.snoc (.g s (tagged 0)))
    (out s) (out t) (.g s (tagged 1)) :=
  EqD.star (X := base) (a := tagged 0) (A := .f s) tail (.ann (.var 0)) step1

example : Regular face (base.snoc (.g s (tagged 0)))
    (out s) (out t) (.g s (tagged 1)) := taggedStep.regular

-- A wrongly unchanged suffix and a missing substitution in the right
-- annotation would both change the expected raw syntax.
example : base.snoc (.g s (tagged 0)) ≠ base.snoc (.g s (.var 0)) := by
  intro h
  cases h
example : out t ≠ .ann (.c t (tagged 1)) (.g t (.var 1)) := by
  intro h
  cases h

end Proto.Integrated.Example

#print axioms Proto.Integrated.D.reindex
#print axioms Proto.Integrated.WF.cross
#print axioms Proto.Integrated.Suffix.reindex
#print axioms Proto.Integrated.EqD.regular
#print axioms Proto.Integrated.EqD.regularity
#print axioms Proto.Integrated.Example.step3
#print axioms Proto.Integrated.Example.taggedStep
#print axioms Proto.Integrated.Example.noLift
#print axioms Proto.Obstruction.no_uniform_substitution
