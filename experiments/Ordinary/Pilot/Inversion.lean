import Pilot.Conversion

/-!
Invert formation, including when the function or pair reached its
current type via conversion. The typing derivation need not end in
introduction. These operations are independent of regularity.
-/
namespace Pilot

variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {A C : Ty n m}
  {P : Ty n (m+1)} {a f : Tm n m}

private def Components (B : Base n) (Γ : Ctx n m) : Ty n m → Type
  | .pi A P | .sigma A P => D B Γ (.ty A) × D B (Γ.snoc A) (.ty P)
  | _ => Unit

private def D.components {n m : Nat} {B : Base n} {Γ : Ctx n m} {A : Ty n m}
    (d : D B Γ (.ty A)) : Components B Γ A :=
  match d with
  | .unitF _ | .pathF .. => ()
  | .piF a p | .sigmaF a p => (a, p)

def D.openPi (d : D B Γ (.ty (.pi A P))) :
    D B Γ (.ty A) × D B (Γ.snoc A) (.ty P) := d.components

def D.openSigma (d : D B Γ (.ty (.sigma A P))) :
    D B Γ (.ty A) × D B (Γ.snoc A) (.ty P) := d.components

def D.instantiate (p : D B (Γ.snoc A) (.ty P))
    (w : D B Γ .ctx) (x : D B Γ (.tm a A)) : D B Γ (.ty (P.sub (Sub.one a))) :=
  p.replace (.one w x)

/-- The right codomain initially lives under the left declaration. -/
def D.changeDomain (p : D B (Γ.snoc A) (.ty P)) (w : D B Γ .ctx)
    (a : D B Γ (.ty A)) (c : D B Γ (.ty C)) (e : D B Γ (.te A C)) :
    D B (Γ.snoc C) (.ty P) :=
  p.changeCtx (CtxEq.snoc (.refl w) c a (.tySym e)).fit

/-- Weaken f, apply it to the new variable, and reopen the fiber. -/
def D.etaBody (d : D B Γ (.tm f (.pi A P))) (w : D B (Γ.snoc A) .ctx) :
    D B (Γ.snoc A) (.tm (.app (f.sub Sub.shift) (.var 0)) P) := by
  have t : D B (Γ.snoc A) (.tm (f.sub Sub.shift)
      (.pi (A.sub Sub.shift) (P.sub (Sub.lift Sub.shift)))) := d.weaken w
  have b := D.app t (.var w 0)
  rw [Ty.reopen] at b
  exact b

end Pilot
