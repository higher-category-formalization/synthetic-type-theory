import LICSModes

/-! Downstream exercises with no additional signature. -/
namespace RSTT.LICS.Examples
open Mode
variable {n : Nat} {Γ : Ctx n}

example {A} (h : Derives Γ (.ty A)) :
    EquivOver Γ (.box op (.box op A)) (.box plain A) :=
  box_comp (μ := op) (ν := op) h

example {A} (h : Derives (Γ.lock sharp) (.ty A)) :
    EquivOver Γ (.box sharp (.box flat A)) (.box sharp A) :=
  box_comp (μ := flat) (ν := sharp) h

example (A : Expr n) : ¬ ∃ T, Derives ((Γ.snoc op A).lock plain) (.tm (.var 0) T) := by
  rw [available]; decide

example {A x} (a : Derives (Γ.lock flat) (.ty A)) (t : Derives (Γ.lock flat) (.tm x A)) :
    Derives Γ (.eq (along flat op A (.intro flat x)) (.intro op x) (.box op A)) :=
  along_beta (bottom op) a t

example {A B f x} (a : Derives (Γ.lock op) (.ty A)) (b : Derives (Γ.lock op) (.ty B))
    (v : Derives (Γ.lock op) (.tm f (arrow A B))) (u : Derives (Γ.lock op) (.tm x A)) :
    Derives Γ (.eq (boxedApp op B (.intro op f) (.intro op x))
      (.intro op (.ap plain f x)) (.box op B)) :=
  boxedApp_beta a b v u

/-- A motive depending on the path variable p itself. -/
def selfPath (A x : Expr n) : Expr (n+2) :=
  .path ((Ctx.second A x).ren Fin.succ) (.var 0) (.var 0)

theorem selfPath_sub (A x y p : Expr n) :
    (selfPath A x).sub (double y p) = .path (.path A x y) p p := by
  have e : ((Ctx.second A x).ren Fin.succ).sub (double y p) =
      (Ctx.second A x).sub (single y) := by rw [Expr.ren_sub]; rfl
  rw [selfPath,Expr.sub,e]
  simp only [Ctx.second,Expr.sub,Expr.drop_single]
  rfl

theorem selfPath_J {A x y p} (a : Derives Γ (.ty A)) (t : Derives Γ (.tm x A))
    (u : Derives Γ (.tm y A)) (v : Derives Γ (.tm p (.path A x y))) :
    Derives Γ (.tm (.ind (selfPath A x) (.refl (.refl x)) y p) (.path (.path A x y) p p)) := by
  have b : Derives (Γ.paths A x) (.ty (selfPath A x)) :=
    .path ((a.second t).weaken plain _) (.last (refl plain) _ _) (.last (refl plain) _ _)
  rw [← selfPath_sub]
  apply Derives.ind a t b _ u v
  rw [selfPath_sub]
  exact .refl (.path a t t) (.refl a t)

/-- The motive depends on the boxed input. The branch sees a different
annotation because the inner mode is op. -/
def selfBox (μ : Mode) (A : Expr n) : Expr (n+1) :=
  .path ((Expr.box μ A).ren Fin.succ) (.var 0) (.var 0)

theorem dependent_beta {A x} (a : Derives (Γ.lock op) (.ty A))
    (t : Derives (Γ.lock op) (.tm x A)) :
    Derives Γ (.eq (.letMod plain op (selfBox op A) (.intro op x)
      (.refl (.intro op (.var 0)))) (.refl (.intro op x))
      (.path (.box op A) (.intro op x) (.intro op x))) := by
  have b : Derives (Γ.snoc plain (.box op A)) (.ty (selfBox op A)) :=
    .path ((Derives.box a).weaken _ _) (.last (refl plain) _ _) (.last (refl plain) _ _)
  have v : Derives (Γ.snoc op A)
      (.tm (.refl (.intro op (.var 0))) ((selfBox op A).sub (branch op))) := by
    have c := b.branchTy
    cases c with
    | path h hx _ => exact .refl h hx
  have e := Derives.letBeta (ν := plain) (μ := op) a b v t
  simp only [selfBox,Expr.sub,Expr.drop_single] at e
  exact e

example : ¬ Derives .empty (.eq (.lit true) (.lit false) .bit) := Finite.noCollapse
end RSTT.LICS.Examples
