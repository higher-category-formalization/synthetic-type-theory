import FlatParameters.Inverse
import FlatParameters.Paths

/-! Flat elimination computes at introductions. In particular the J-term
in Axiom 3 has the required type and sends reflexivity to boxed reflexivity. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b x y z t p : Expr} {i j : Nat} {ν : Mode}

theorem branchTyped (h : Judges (Γ.snoc (ν ⋆ flat) a) t (branch b))
    (k : Judges (Γ.lock (ν ⋆ flat)) x a) :
    Judges Γ (Expr.subst 0 x t) (Expr.subst 0 (.one .introFlat x) b) := by
  rw [← branch_inst]
  exact h.inst k

theorem letFlatIntro (c : Cell ν plain) (ha : Judges (Γ.lock (ν ⋆ flat)) a (.univ i))
    (hb : Judges (Γ.snoc ν (.one .flat a)) b (.univ j))
    (h : Judges (Γ.snoc (ν ⋆ flat) a) t (branch b)) (k : Judges (Γ.lock (ν ⋆ flat)) x a) :
    let u := Expr.one .introFlat x
    let w := Expr.bind .letFlat u t
    let r := Expr.subst 0 x t
    let d := Expr.subst 0 u b
    Judges Γ w d ∧ Conv w r ∧ Judges Γ r d := by
  have v : Judges ((Γ.lock ν).lock flat) x a := by rw [Env.lock_lock]; exact k
  exact ⟨.letFlat c ha hb h (.introFlat v), .letFlat, branchTyped h k⟩

theorem codeTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (code x z) (.univ i) := by
  have k : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) :=
    Judges.top (bottom _)
  exact Judges.letFlat (b:=.univ i) (LICS.Mode.refl plain) ha (.typeU _)
    (.flat (.ident (ha.wkLock a flat) (hx.wkLock a flat) k)) hz

theorem codeMotiveTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (codeMotive a x) (motive i (.one .flat a) (.one .introFlat x)) := by
  let d := Expr.one .flat a
  have k : Judges (Γ.bind d) (.var 0) (d.wk 0) := .here
  have h := codeTyped (ha.wkLock d) (hx.wkLock d) k
  have v := Judges.ident ((Judges.flat ha).wk d) ((Judges.introFlat hx).wk d) k
  exact .lam (.flat ha) (.lam v (h.wk _))

theorem sub_code (s : Sub) (x z : Expr) :
    sub s (code x z) = code (sub s x) (sub s z) := by
  simp only [code, sub, sub_wk]; rfl

theorem wk_codeMotive (a x : Expr) :
    (codeMotive a x).wk 0 = codeMotive (a.wk 0) (x.wk 0) := by
  rw [← rename_succ, ← rename_succ, ← rename_succ]
  simp only [codeMotive, code, rename, ren_wk]; rfl

theorem codeBeta (a x y p : Expr) :
    Conv (evaluate (codeMotive a x) (.one .introFlat y) p) (pathTarget x y) := by
  apply Conv.trans (ignorePath _ _ _ _ _)
  rw [← sub_replace, sub_code, sub_replace (x.wk 0), Expr.sub_wk]
  apply Conv.trans .letFlat
  simp only [Expr.subst, Expr.sub_wk]
  exact .refl _

theorem codeBase (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (.one .introFlat (.one .refl x))
      (evaluate (codeMotive a x) (.one .introFlat x) (.one .refl (.one .introFlat x))) := by
  have k := (codeMotiveTyped ha hx).app (.introFlat hx)
  rw [← sub_replace, sub_fn, sub_replace, identAt, Expr.subst, Expr.sub_wk] at k
  exact Judges.conv (.introFlat (.refl hx)) (k.applyFn (.refl (.introFlat hx)))
    (codeBeta _ _ _ _).symm

theorem pathMapBeta (i : Nat) (a x : Expr) :
    Conv (.two .app (pathMap i a x x) (.one .refl (.one .introFlat x)))
      (.one .introFlat (.one .refl x)) := .ind

theorem pathSourceTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a) :
    Judges Γ (pathSource x y) (.univ i) :=
  .ident (.flat ha) (.introFlat hx) (.introFlat hy)

theorem pathTargetTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a) :
    Judges Γ (pathTarget x y) (.univ i) :=
  .flat (.ident ha hx hy)

theorem pathMapTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a) :
    Judges Γ (pathMap i a x y) ((pathSource x y).fn (pathTarget x y)) := by
  have h := Judges.based (.flat ha) (.introFlat hx) (codeMotiveTyped ha hx)
    (codeBase ha hx) (.introFlat hy)
  refine h.conv ((pathSourceTyped ha hx hy).fn (pathTargetTyped ha hx hy))
    (.bind (.refl _) ?_)
  rw [wk_codeMotive]
  exact codeBeta _ _ _ _

theorem axiom3Typed (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a) :
    Judges Γ (axiom3 i a x y) (.univ i) := by
  simpa only [axiom3, Nat.max_self] using invertibleTyped (pathSourceTyped ha hx hy)
    (pathTargetTyped ha hx hy) (pathMapTyped ha hx hy)

theorem pathMapComputes (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) :
    let q := Expr.two .app (pathMap i a x x) (.one .refl (.one .introFlat x))
    let r := Expr.one .introFlat (.one .refl x)
    Judges Γ q (pathTarget x x) ∧ Conv q r ∧ Judges Γ r (pathTarget x x) :=
  ⟨(pathMapTyped ha hx hx).applyFn (.refl (.introFlat hx)), pathMapBeta _ _ _,
    .introFlat (.refl hx)⟩

theorem unboxPath (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a)
    (hp : Judges Γ p (pathSource x y)) :
    Judges Γ (.one .out (.two .app (pathMap i a x y) p)) (.two .ident x y) :=
  .out ((pathMapTyped ha hx hy).applyFn hp)

theorem boxPath (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a)
    (hp : Judges (Γ.lock flat) p (.two .ident x y)) :
    Judges Γ (inverseTerm (.two .flatId x y) (.one .introFlat p)) (pathSource x y) :=
  inverseAt (.flatId ha hx hy) (.introFlat hp)

theorem boxPathLaw (ha : Judges (Γ.lock flat) a (.univ i))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a)
    (hp : Judges Γ p (pathTarget x y)) :
    Judges Γ (counitPath (.two .flatId x y) p) (.two .ident
      (.two .app (pathMap i a x y) (inverseTerm (.two .flatId x y) p)) p) :=
  rightLaw (.flatId ha hx hy) hp

end RSTT.FlatParameters
