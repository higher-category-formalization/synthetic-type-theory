import Foundation.RSTT.Ordinary.Derived.Identity.Induction

/-!
# Path operations and internal witnesses

`Witness` packages a raw term with its derivation. Keeping both allows
projection, application, and abstraction without asking Lean to infer
the syntax of a long composite proof.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

structure Witness (B : Base T n) (Γ : Ctx S n m) (A : Ty S n m) where
  term : Tm S n m
  typed : HasType B Γ term A

def Derivation.witness (x : HasType B Γ a A) : Witness B Γ A := ⟨a, x⟩

def Witness.convert (u : Witness B Γ A) (e : TyEq B Γ A D) : Witness B Γ D :=
  ⟨_, .conv u.typed e⟩

def Witness.lam (u : Witness B (Γ.snoc A) P) : Witness B Γ (.pi A P) :=
  ⟨_, .lam u.typed.regular.ctx.openCtx.2 u.typed⟩

def Witness.pair (h : IsType B (Γ.snoc A) P) (x : HasType B Γ a A)
    (u : Witness B Γ (P.sub (TSub.one a))) : Witness B Γ (.sigma A P) :=
  ⟨_, .pair x.regular.out h x u.typed⟩

def Witness.subst {σ : TSub S n m l} (u : Witness B Γ A) (s : TypedSubst B Γ Θ σ) :
    Witness B Θ (A.sub σ) := ⟨_, u.typed.replace s⟩

def Witness.wk (u : Witness B Γ A) (h : IsType B Γ D) :
    Witness B (Γ.snoc D) (A.sub TSub.shift) := ⟨_, u.typed.wk h⟩

def Witness.inst (u : Witness B (Γ.snoc A) P) (x : HasType B Γ a A) :
    Witness B Γ (P.sub (TSub.one a)) := u.subst (.one x.regular.ctx x)

def Derivation.arr (h : IsType B Γ A) (g : IsType B Γ D) : IsType B Γ (A.arrow D) :=
  .piF h (g.wk h)

def Derivation.applyArrow (g : HasType B Γ f (A.arrow D)) (x : HasType B Γ a A) :
    HasType B Γ (.app f a) D := by
  have t := Derivation.app g x
  rw [Ty.drop_inst] at t
  exact t

def Derivation.arrowCongr (g : HasType B Γ f (A.arrow D)) (e : TmEq B Γ a b A) :
    TmEq B Γ (.app f a) (.app f b) D := by
  have t := (Derivation.refl g).appCongr e
  rw [Ty.drop_inst] at t
  exact t

theorem Ty.arrow_sub (A D : Ty S n m) (σ : TSub S n m l) :
    (A.arrow D).sub σ = (A.sub σ).arrow (D.sub σ) := by
  rw [arrow, sub, shift_sub]
  rfl

abbrev Path (B : Base T n) (Γ : Ctx S n m) (A : Ty S n m) (a b : Tm S n m) :=
  Witness B Γ (.path A a b)

def Derivation.toPath (e : TmEq B Γ a b A) : Path B Γ A a b :=
  let r := e.regular
  ⟨_, .conv (.introId r.out.2.1) (.pathEq (.tyRefl r.out.1) (.refl r.out.2.1) e)⟩

def Witness.changeEnds (u : Path B Γ A a b) (e : TmEq B Γ a c A) (g : TmEq B Γ b d A) :
    Path B Γ A c d :=
  u.convert (.pathEq (.tyRefl e.regular.out.1) e g)

/-- Concatenation, by transport in the family of paths from a. -/
def Witness.concat (u : Path B Γ A a b) (v : Path B Γ A b c) : Path B Γ A a c := by
  let x := u.typed.regular.out.openPath.2.1
  have w := x.fromPoint.transport (d := u.term) v.typed (by
    rw [Ty.fromPoint_inst]
    exact u.typed)
  rw [Ty.fromPoint_inst] at w
  exact w.witness

def Ty.toPoint (A : Ty S n m) (a : Tm S n m) : Ty S n (m+1) :=
  .path (A.sub TSub.shift) (.var 0) (a.sub TSub.shift)

theorem Ty.toPoint_inst (A : Ty S n m) (a b : Tm S n m) :
    (A.toPoint a).sub (TSub.one b) = .path A b a := by
  rw [toPoint, sub, Ty.drop_inst, Tm.drop_inst]
  rfl

def Derivation.toPoint (x : HasType B Γ a A) : IsType B (Γ.snoc A) (A.toPoint a) :=
  let h := x.regular.out
  .pathF (h.wk h) h.newest (x.wk h)

def Witness.reverse (u : Path B Γ A a b) : Path B Γ A b a := by
  let x := u.typed.regular.out.openPath.2.1
  have w := x.toPoint.transport (d := .refl a) u.typed (by
    rw [Ty.toPoint_inst]
    exact .introId x)
  rw [Ty.toPoint_inst] at w
  exact w.witness

def Ty.imagePath (D : Ty S n m) (f a : Tm S n m) : Ty S n (m+1) :=
  .path (D.sub TSub.shift) ((f.app a).sub TSub.shift) f.expand

theorem Ty.imagePath_inst (D : Ty S n m) (f a b : Tm S n m) :
    (D.imagePath f a).sub (TSub.one b) = .path D (f.app a) (f.app b) := by
  rw [imagePath, sub, Ty.drop_inst, Tm.drop_inst, Tm.expand, Tm.sub, Tm.drop_inst]
  rfl

def Derivation.imagePath (g : HasType B Γ f (A.arrow D)) (x : HasType B Γ a A) :
    IsType B (Γ.snoc A) (D.imagePath f a) :=
  let y := g.applyArrow x
  let h := x.regular.out
  .pathF (y.regular.out.wk h) (y.wk h) g.expand

def Tm.ap (A D : Ty S n m) (f a b p : Tm S n m) : Tm S n m :=
  .transport A (D.imagePath f a) a b p (.refl (f.app a))

def Derivation.ap (g : HasType B Γ f (A.arrow D)) (e : HasType B Γ p (.path A a b)) :
    HasType B Γ (.ap A D f a b p) (.path D (f.app a) (f.app b)) := by
  let x := e.regular.out.openPath.2.1
  rw [← Ty.imagePath_inst]
  exact (g.imagePath x).transport e (by rw [Ty.imagePath_inst]; exact .introId (g.applyArrow x))

def Derivation.apBeta (g : HasType B Γ f (A.arrow D)) (x : HasType B Γ a A) :
    TmEq B Γ (.ap A D f a a (.refl a)) (.refl (f.app a)) (.path D (f.app a) (f.app a)) := by
  rw [← Ty.imagePath_inst]
  exact (g.imagePath x).transportBeta x (by rw [Ty.imagePath_inst]; exact .introId (g.applyArrow x))

def Witness.ap (u : Path B Γ A a b) (g : HasType B Γ f (A.arrow D)) :
    Path B Γ D (f.app a) (f.app b) := (g.ap u.typed).witness

end RSTT.Ordinary
