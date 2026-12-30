import LICSModes.Comparison

/-!
Derived maps along cells and the application map for modal function
types. The equations are derivable judgmental computations.
-/
namespace RSTT.LICS
open Mode
variable {n : Nat} {Γ : Ctx n} {A B : Expr n} {ν μ : Mode}

def letConst (μ : Mode) (B u : Expr n) (v : Expr (n+1)) :=
  Expr.letMod plain μ (B.ren Fin.succ) u v

theorem Expr.drop_branch (t : Expr n) (μ) :
    (t.ren Fin.succ).sub (branch μ) = t.ren Fin.succ :=
  t.drop_plug (.intro μ (.var 0))

theorem letConst_typed {u v} (a : Derives (Γ.lock μ) (.ty A)) (b : Derives Γ (.ty B))
    (w : Derives (Γ.snoc μ A) (.tm v (B.ren Fin.succ)))
    (t : Derives Γ (.tm u (.box μ A))) : Derives Γ (.tm (letConst μ B u v) B) := by
  have d : Derives (Γ.snoc μ A) (.tm v ((B.ren Fin.succ).sub (branch μ))) := by
    rwa [Expr.drop_branch]
  have e := Derives.letMod (ν := plain) (μ := μ) a (b.weaken _ _) d t
  rw [Expr.drop_single] at e; exact e

theorem letConst_beta {x v} (a : Derives (Γ.lock μ) (.ty A)) (b : Derives Γ (.ty B))
    (w : Derives (Γ.snoc μ A) (.tm v (B.ren Fin.succ)))
    (t : Derives (Γ.lock μ) (.tm x A)) :
    Derives Γ (.eq (letConst μ B (.intro μ x) v) (v.sub (single x)) B) := by
  have d : Derives (Γ.snoc μ A) (.tm v ((B.ren Fin.succ).sub (branch μ))) := by
    rwa [Expr.drop_branch]
  have e := Derives.letBeta (ν := plain) (μ := μ) a (b.weaken _ _) d t
  rw [Expr.drop_single] at e; exact e

def along (μ ν : Mode) (A u : Expr n) :=
  letConst μ (.box ν A) u (.intro ν (.var 0))

theorem along_typed {u} (h : Cell μ ν) (a : Derives (Γ.lock μ) (.ty A))
    (t : Derives Γ (.tm u (.box μ A))) :
    Derives Γ (.tm (along μ ν A u) (.box ν A)) :=
  letConst_typed a (.box (a.key h)) (.intro (.last h Γ A)) t

theorem along_beta {x} (h : Cell μ ν) (a : Derives (Γ.lock μ) (.ty A))
    (t : Derives (Γ.lock μ) (.tm x A)) :
    Derives Γ (.eq (along μ ν A (.intro μ x)) (.intro ν x) (.box ν A)) :=
  letConst_beta (v := .intro ν (.var 0)) a (.box (a.key h)) (.intro (.last h Γ A)) t

theorem along_sub {m} (u : Expr n) (s : Subst n m) :
    (along μ ν A u).sub s = along μ ν (A.sub s) (u.sub s) := by
  simp only [along,letConst,Expr.sub,Expr.sub_succ,lift_zero]

def arrow (A B : Expr n) := Expr.pi plain A (B.ren Fin.succ)

theorem arrow_ren {m} (r : Ren n m) :
    (arrow A B).ren r = arrow (A.ren r) (B.ren r) := by
  simp only [arrow,Expr.ren,Expr.ren_succ]

theorem arrow_ty (a : Derives Γ (.ty A)) (b : Derives Γ (.ty B)) :
    Derives Γ (.ty (arrow A B)) := .pi a (b.weaken _ _)

theorem arrow_app {f x} (hf : Derives Γ (.tm f (arrow A B))) (hx : Derives Γ (.tm x A)) :
    Derives Γ (.tm (.ap plain f x) B) := by
  have e := Derives.ap (μ := plain) (B := B.ren Fin.succ) hf hx
  rw [Expr.drop_single] at e; exact e

def appBody (μ : Mode) : Expr (n+2) := .intro μ (.ap plain (.var (Fin.succ 0)) (.var 0))

def boxedApp (μ : Mode) (B f x : Expr n) :=
  letConst μ (.box μ B) f
    (letConst μ (.box μ (B.ren Fin.succ)) (x.ren Fin.succ) (appBody μ))

theorem appBody_typed (Γ : Ctx n) (μ) (A B) :
    Derives ((Γ.snoc μ (arrow A B)).snoc μ (A.ren Fin.succ))
      (.tm (appBody μ) (.box μ ((B.ren Fin.succ).ren Fin.succ))) := by
  have f := Derives.last (Mode.refl μ) Γ (arrow A B)
  have w := (RenOK.wk (Γ.snoc μ (arrow A B)) μ (A.ren Fin.succ)).lock μ
  have g := f.ren w
  simp only [Judg.ren,arrow_ren] at g
  exact .intro (arrow_app g (.last (Mode.refl μ) _ _))

theorem boxedApp_body {x} (a : Derives (Γ.lock μ) (.ty A))
    (b : Derives (Γ.lock μ) (.ty B)) (u : Derives Γ (.tm x (.box μ A))) :
    Derives (Γ.snoc μ (arrow A B))
      (.tm (letConst μ (.box μ (B.ren Fin.succ)) (x.ren Fin.succ) (appBody μ))
        (.box μ (B.ren Fin.succ))) := by
  have w := RenOK.wk Γ μ (arrow A B)
  exact letConst_typed (a.ren (w.lock μ)) (.box (b.ren (w.lock μ)))
    (appBody_typed Γ μ A B) (u.ren w)

theorem boxedApp_typed {f x} (a : Derives (Γ.lock μ) (.ty A))
    (b : Derives (Γ.lock μ) (.ty B))
    (v : Derives Γ (.tm f (.box μ (arrow A B)))) (u : Derives Γ (.tm x (.box μ A))) :
    Derives Γ (.tm (boxedApp μ B f x) (.box μ B)) :=
  letConst_typed (arrow_ty a b) (.box b) (boxedApp_body a b u) v

theorem boxedApp_beta {f x} (a : Derives (Γ.lock μ) (.ty A))
    (b : Derives (Γ.lock μ) (.ty B))
    (v : Derives (Γ.lock μ) (.tm f (arrow A B))) (u : Derives (Γ.lock μ) (.tm x A)) :
    Derives Γ (.eq (boxedApp μ B (.intro μ f) (.intro μ x))
      (.intro μ (.ap plain f x)) (.box μ B)) := by
  have e := letConst_beta (arrow_ty a b) (.box b) (boxedApp_body a b (.intro u)) v
  apply Derives.eqTrans e
  have w := v.ren ((RenOK.wk Γ μ A).lock μ)
  simp only [Judg.ren,arrow_ren] at w
  have d := letConst_beta (v := .intro μ (.ap plain (f.ren Fin.succ) (.var 0)))
    a (.box b) (.intro (arrow_app w (.last (Mode.refl μ) _ _))) u
  simp only [letConst,Expr.sub,Expr.sub_succ,Expr.drop_single,lift_succ,lift_zero,appBody] at d ⊢
  exact d

end RSTT.LICS
