import Foundation.RSTT.Ordinary.Derived.Identity.Paths
import Foundation.RSTT.Ordinary.Derived.Diagram

/-!
# Internal contractibility

A contraction is a center c together with paths c = x for all x.
No strict computation at the center is assumed.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

def Ty.cone (A : Ty S n m) (a : Tm S n m) : Ty S n m := .pi A (A.fromPoint a)

def Ty.isContr (A : Ty S n m) : Ty S n m :=
  .sigma A ((A.sub TSub.shift).cone (.var 0))

theorem Ty.cone_sub (A : Ty S n m) (a : Tm S n m) (σ : TSub S n m l) :
    (A.cone a).sub σ = (A.sub σ).cone (a.sub σ) := by
  rw [cone, sub, fromPoint_sub]
  rfl

theorem Ty.cone_inst (A : Ty S n m) (a : Tm S n m) :
    ((A.sub TSub.shift).cone (.var 0)).sub (TSub.one a) = A.cone a := by
  rw [cone_sub, drop_inst]
  rfl

theorem Ty.isContr_sub (A : Ty S n m) (σ : TSub S n m l) :
    A.isContr.sub σ = (A.sub σ).isContr := by
  rw [isContr, sub, cone_sub, shift_sub]
  rfl

def Derivation.cone (x : HasType B Γ a A) : IsType B Γ (A.cone a) :=
  .piF x.regular.out x.fromPoint

def Derivation.isContr (h : IsType B Γ A) : IsType B Γ A.isContr :=
  .sigmaF h h.newest.cone

abbrev Contr (B : Base T n) (Γ : Ctx S n m) (A : Ty S n m) := Witness B Γ A.isContr

def Witness.center (u : Contr B Γ A) : HasType B Γ u.term.fst A := .fst u.typed

def Witness.line (u : Contr B Γ A) (x : HasType B Γ a A) : Path B Γ A u.term.fst a := by
  have w := Derivation.snd u.typed
  rw [Ty.cone_inst] at w
  have t := Derivation.app w x
  rw [Ty.fromPoint_inst] at t
  exact t.witness

def Witness.join (u : Contr B Γ A) (x : HasType B Γ a A) (y : HasType B Γ b A) :
    Path B Γ A a b := (u.line x).reverse.concat (u.line y)

def Witness.weakenContr (u : Contr B Γ A) (h : IsType B Γ D) :
    Contr B (Γ.snoc D) (A.sub TSub.shift) := by
  refine ⟨u.term.sub TSub.shift, ?_⟩
  rw [← Ty.isContr_sub]
  exact u.typed.wk h

def contract (x : HasType B Γ a A)
    (k : Path B (Γ.snoc A) (A.sub TSub.shift) (a.sub TSub.shift) (.var 0)) :
    Contr B Γ A := by
  let h := x.regular.out
  refine Witness.pair h.newest.cone x ?_
  rw [Ty.cone_inst]
  exact k.lam

/-- Transport contractibility along a homotopy retract. The equation
is a path in the context extended by a fresh element of the retract. -/
def contractRetract {g : Tm S n m} (i : HasType B Γ f (A.arrow D))
    (r : HasType B Γ g (D.arrow A))
    (h : Path B (Γ.snoc A) (A.sub TSub.shift) (.app (g.sub TSub.shift) f.expand) (.var 0))
    (u : Contr B Γ D) : Contr B Γ A := by
  let t := i.regular.out.openPi.1
  have s := r.wk t
  simp only [Judgment.sub, Ty.arrow_sub] at s
  let k := (u.weakenContr t).line i.expand
  refine contract (r.applyArrow u.center) ?_
  exact (k.ap s).concat h

def JudgmentalRetract.contract {g : Tm S n m} (h : JudgmentalRetract B Γ A D f g)
    (u : Contr B Γ D) : Contr B Γ A :=
  contractRetract h.inclusion h.retraction h.homotopy.expand.witness u

def JudgmentalIso.contractRight {g : Tm S n m} (h : JudgmentalIso B Γ A D f g)
    (u : Contr B Γ A) : Contr B Γ D :=
  (JudgmentalRetract.mk h.backward h.forward h.right).contract u

end RSTT.Ordinary
