import Tests.Ordinary.Simplicial

/-!
Exercise the public rules with a motive that mentions the entire pair.
The branch uses both fields. The instantiated pair also contains a free variable.
-/
open RSTT RSTT.Ordinary
namespace Tests.Ordinary.Derived

variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m} {P C : Ty S n (m+1)}

/-- C(z) = Id (Σ A P) z z. -/
def motive (A : Ty S n m) (P : Ty S n (m+1)) : Ty S n (m+1) :=
  .path ((Ty.sigma A P).sub TSub.shift) (.var 0) (.var 0)

def formed (s : IsType B Γ (.sigma A P)) :
    IsType B (Γ.snoc (.sigma A P)) (motive A P) :=
  .pathF (s.pairCtx.lookup 0) (.var s.pairCtx 0) (.var s.pairCtx 0)

def branch : Tm S n (m+2) := .refl (.pair (.var 1) (.var 0))

def method (s : IsType B Γ (.sigma A P)) :
    HasType B ((Γ.snoc A).snoc P) branch ((motive A P).sub TSub.pack) := by
  rw [motive, Ty.sub, Ty.sub_comp]
  exact .introId s.pairFields

example {z : Tm S n m} (w : HasType B Γ z (.sigma A P)) :
    HasType B Γ (Tm.refl (.pair (.fst z) (.snd z))) (.path (.sigma A P) z z) := by
  let s := w.regular.out
  have h := (formed s).sigmaElim (method s) w
  rw [motive, Ty.sub, Ty.drop_inst] at h
  exact h

def compute {a b : Tm S n m} (p : IsType B (Γ.snoc A) P)
    (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TmEq B Γ (.refl (.pair (.fst (.pair a b)) (.snd (.pair a b)))) (.refl (.pair a b))
      (.path (.sigma A P) (.pair a b) (.pair a b)) := by
  let s := Derivation.sigmaF x.regular.out p
  have h := (formed s).sigmaElimBeta (method s) x y
  rw [motive, Ty.sub, Ty.drop_inst] at h
  exact h

-- Both maps are internal. The codomain under the second lambda
-- explicitly pairs the two fresh variables.
example (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B Γ .curryMap (.arrow (.pi (.sigma A P) C)
      (.pi A (.pi P (C.sub (TSub.snoc TSub.dropTwo (.pair (.var 1) (.var 0))))))) :=
  c.curryMap

example (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B Γ .uncurryMap (.arrow (A.curried P C) (.pi (.sigma A P) C)) :=
  c.uncurryMap

example (c : IsType B (Γ.snoc (.sigma A P)) C) :
    TmEq B Γ (.compose .uncurryMap .curryMap) (.lam (.var 0))
      (.arrow (.pi (.sigma A P) C) (.pi (.sigma A P) C)) :=
  c.uncurryComposeCurry

example (c : IsType B (Γ.snoc (.sigma A P)) C) :
    TmEq B Γ (.compose .curryMap .uncurryMap) (.lam (.var 0))
      (.arrow (A.curried P C) (A.curried P C)) :=
  c.curryComposeUncurry

section
open Tests.Ordinary.Interval RSTT.Simplicial

def family : IsType base (Θ.snoc (F s)) (G s (.var 0)) :=
  let w := Derivation.snoc target (target.lookup 0)
  .pathF (w.lookup 0) (.var w 0) (.var w 0)

def resultPair : Tm sig 2 1 := .pair tag (.refl tag)

example : TmEq base Θ (.refl (.pair (.fst resultPair) (.snd resultPair))) (.refl resultPair)
    (.path (.sigma (F s) (G s (.var 0))) resultPair resultPair) :=
  compute family tagged (.introId tagged)

def domain : Ty sig 2 1 := .sigma (F s) (G s (.var 0))

example : TmEq base Θ (.compose .uncurryMap .curryMap) .identity
    (.arrow (.pi domain (motive (F s) (G s (.var 0))))
      (.pi domain (motive (F s) (G s (.var 0))))) :=
  (formed (.sigmaF (target.lookup 0) family)).uncurryComposeCurry

end
end Tests.Ordinary.Derived
