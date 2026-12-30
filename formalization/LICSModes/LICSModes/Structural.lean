import LICSModes.Rules

/-!
Structural induction over all four judgments. The universal suffix in
SubOK permits substitution both under locks and under arbitrary future
extensions. No closure under substitution is postulated in the rules.
-/
namespace RSTT.LICS
open Mode
variable {l m n : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}

theorem RenOK.paths {r : Ren m n} (e : RenOK Γ Δ r) (A x) :
    RenOK (Γ.paths (A.ren r) (x.ren r)) (Δ.paths A x) (LICS.up (LICS.up r)) := by
  simpa only [Ctx.paths,Ctx.second,Expr.ren,Expr.ren_succ,up_zero] using
    (e.up plain A).up plain (Ctx.second A x)

set_option maxHeartbeats 1600000 in
theorem Derives.ren {j : Judg m} {r : Ren m n}
    (d : Derives Δ j) (e : RenOK Γ Δ r) : Derives Γ (j.ren r) := by
  induction d generalizing n <;>
    simp only [Judg.ren, Expr.ren, Expr.ren_single, Expr.ren_double, Expr.ren_succ,
      up_zero]
  case var h => rw [← e.type]; exact .var (e.use _ _ h)
  case one => exact .one
  case star => exact .star
  case bit => exact .bit
  case lit => exact .lit
  case cond h1 h2 h3 h4 =>
    simp only [Judg.ren,Expr.ren_single,Expr.ren] at h2 h3
    have ah1 := (h1 (e.up _ _))
    exact .cond ah1 (h2 e) (h3 e) (h4 e)
  case sigma h1 h2 => exact .sigma (h1 e) (h2 (e.up _ _))
  case pair h1 h2 h3 h4 =>
    simp only [Judg.ren,Expr.ren_single] at h4
    exact .pair (h1 e) (h2 (e.up _ _)) (h3 e) (h4 e)
  case fst h1 => exact .fst (h1 e)
  case snd h1 => exact .snd (h1 e)
  case path h1 h2 h3 => exact .path (h1 e) (h2 e) (h3 e)
  case refl h1 h2 => exact .refl (h1 e) (h2 e)
  case ind h1 h2 h3 h4 h5 h6 =>
    simp only [Judg.ren,Expr.ren_double,Expr.ren] at h4
    exact .ind (h1 e) (h2 e) (h3 (e.paths _ _)) (h4 e) (h5 e) (h6 e)
  case pi h1 h2 => exact .pi (h1 (e.lock _)) (h2 (e.up _ _))
  case lam h1 h2 h3 =>
    exact .lam (h1 (e.lock _)) (h2 (e.up _ _)) (h3 (e.up _ _))
  case ap h1 h2 => exact .ap (h1 e) (h2 (e.lock _))
  case box h1 => exact .box (h1 (e.lock _))
  case intro h1 => exact .intro (h1 (e.lock _))
  case letMod h1 h2 h3 h4 =>
    have ah2 := (h2 (e.up _ _))
    have ah3 := (h3 (e.up _ _))
    rw [Judg.ren,motive_ren] at ah3
    exact .letMod (h1 (e.lock _)) ah2 ah3 (h4 (e.lock _))
  case eqRefl h1 => exact .eqRefl (h1 e)
  case eqSymm h1 => exact .eqSymm (h1 e)
  case eqTrans h1 h2 => exact .eqTrans (h1 e) (h2 e)
  case tyRefl h1 => exact .tyRefl (h1 e)
  case tySymm h1 => exact .tySymm (h1 e)
  case tyTrans h1 h2 => exact .tyTrans (h1 e) (h2 e)
  case conv h1 h2 => exact .conv (h1 e) (h2 e)
  case eqConv h1 h2 => exact .eqConv (h1 e) (h2 e)
  case tyCong h1 h2 => exact .tyCong (h1 (e.lock _)) (h2 (e.up _ _))
  case congr h1 h2 => exact .congr (h1 (e.lock _)) (h2 (e.up _ _))
  case piCong h1 h2 h3 =>
    exact .piCong (h1 (e.lock _)) (h2 (e.up _ _)) (h3 (e.up _ _))
  case sigmaCong h1 h2 h3 =>
    exact .sigmaCong (h1 e) (h2 (e.up _ _)) (h3 (e.up _ _))
  case boxCong h1 => exact .boxCong (h1 (e.lock _))
  case lamCong h1 h2 h3 =>
    exact .lamCong (h1 (e.lock _)) (h2 (e.up _ _)) (h3 (e.up _ _))
  case beta h1 h2 h3 h4 =>
    exact .beta (h1 (e.lock _)) (h2 (e.up _ _)) (h3 (e.up _ _)) (h4 (e.lock _))
  case eta h1 h2 h3 => exact .eta (h1 (e.lock _)) (h2 (e.up _ _)) (h3 e)
  case letBeta h1 h2 h3 h4 =>
    have ah2 := (h2 (e.up _ _))
    have ah3 := (h3 (e.up _ _))
    rw [Judg.ren,motive_ren] at ah3
    exact .letBeta (h1 (e.lock _)) ah2 ah3 (h4 (e.lock _))
  case indBeta h1 h2 h3 h4 =>
    simp only [Judg.ren,Expr.ren_double,Expr.ren] at h4
    exact .indBeta (h1 e) (h2 e) (h3 (e.paths _ _)) (h4 e)
  case fstBeta h1 h2 h3 h4 =>
    simp only [Judg.ren,Expr.ren_single] at h4
    exact .fstBeta (h1 e) (h2 (e.up _ _)) (h3 e) (h4 e)
  case sndBeta h1 h2 h3 h4 =>
    simp only [Judg.ren,Expr.ren_single] at h4
    exact .sndBeta (h1 e) (h2 (e.up _ _)) (h3 e) (h4 e)
  case pairEta h1 => exact .pairEta (h1 e)
  case condTrue h1 h2 h3 =>
    simp only [Judg.ren,Expr.ren_single,Expr.ren] at h2 h3
    have ah1 := (h1 (e.up _ _))
    exact .condTrue ah1 (h2 e) (h3 e)
  case condFalse h1 h2 h3 =>
    simp only [Judg.ren,Expr.ren_single,Expr.ren] at h2 h3
    have ah1 := (h1 (e.up _ _))
    exact .condFalse ah1 (h2 e) (h3 e)
  case modPath h1 h2 h3 h4 =>
    exact .modPath (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case unmodPath h1 h2 h3 h4 =>
    exact .unmodPath (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case sect h1 h2 h3 h4 =>
    exact .sect (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case retr h1 h2 h3 h4 =>
    exact .retr (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case modBeta h1 h2 => exact .modBeta (h1 (e.lock _)) (h2 (e.lock _))

theorem Derives.key {j : Judg n} {μ ν} (h : Cell μ ν)
    (d : Derives (Γ.lock μ) j) : Derives (Γ.lock ν) j := by
  have k := d.ren (RenOK.key Γ h)
  cases j <;> simpa only [Judg.ren, Expr.ren_id] using k

theorem Derives.weaken {j : Judg n} (d : Derives Γ j) (μ A) :
    Derives (Γ.snoc μ A) (j.ren Fin.succ) := d.ren (.wk Γ μ A)

def SubOK (Γ : Ctx n) (Δ : Ctx m) (s : Subst m n) : Prop :=
  ∀ i ρ, Δ.use i ρ → Derives (Γ.lock ρ) (.tm (s i) ((Δ.type i).sub s))

namespace SubOK
variable {s : Subst m n}

theorem ofRen {r : Ren m n} (e : RenOK Γ Δ r) :
    SubOK Γ Δ (Expr.var ∘ r) := by
  intro i ρ h
  rw [Expr.var_ren, ← e.type]
  apply Derives.var
  change Γ.use _ (ρ ⋆ plain)
  rw [right]; exact e.use i ρ h

theorem ident (Γ : Ctx n) : SubOK Γ Γ Expr.var := ofRen (.ident Γ)
theorem key (Γ : Ctx n) {μ ν} (h : Cell μ ν) :
    SubOK (Γ.lock ν) (Γ.lock μ) Expr.var := ofRen (.key Γ h)

theorem lock (e : SubOK Γ Δ s) (μ) : SubOK (Γ.lock μ) (Δ.lock μ) s := by
  intro i ρ h; rw [Ctx.lock_lock]; exact e i _ h

theorem pair (e : SubOK Γ Δ s) {μ x A} (hx : Derives (Γ.lock μ) (.tm x (A.sub s))) :
    SubOK Γ (Δ.snoc μ A) (Fin.cases x s) := by
  intro i ρ h
  cases i using Fin.cases with
  | zero =>
    change Derives _ (.tm x ((A.ren Fin.succ).sub _))
    rw [Expr.ren_sub]; exact hx.key h
  | succ i =>
    change Derives _ (.tm (s i) (((Δ.type i).ren Fin.succ).sub _))
    rw [Expr.ren_sub]; exact e i ρ h

theorem single {μ x A} (hx : Derives (Γ.lock μ) (.tm x A)) :
    SubOK Γ (Γ.snoc μ A) (LICS.single x) := by
  apply pair (ident Γ)
  rwa [Expr.sub_id]

theorem lift (e : SubOK Γ Δ s) (μ A) :
    SubOK (Γ.snoc μ (A.sub s)) (Δ.snoc μ A) (LICS.lift s) := by
  intro i ρ h
  cases i using Fin.cases with
  | zero =>
    change Derives _ (.tm (.var 0) ((A.ren Fin.succ).sub _))
    rw [Expr.sub_succ]
    apply Derives.var
    change Cell μ (ρ ⋆ plain)
    rwa [right]
  | succ i =>
    change Derives _ (.tm ((s i).ren Fin.succ) (((Δ.type i).ren Fin.succ).sub _))
    rw [Expr.sub_succ]
    exact (e i ρ h).ren ((RenOK.wk Γ μ (A.sub s)).lock ρ)

theorem paths (e : SubOK Γ Δ s) (A x) :
    SubOK (Γ.paths (A.sub s) (x.sub s)) (Δ.paths A x) (LICS.lift (LICS.lift s)) := by
  simpa only [Ctx.paths,Ctx.second,Expr.sub,Expr.sub_succ,lift_zero] using
    (e.lift plain A).lift plain (Ctx.second A x)

end SubOK

set_option maxHeartbeats 1600000 in
theorem Derives.sub {j : Judg m} {s : Subst m n}
    (d : Derives Δ j) (e : SubOK Γ Δ s) : Derives Γ (j.sub s) := by
  induction d generalizing n <;>
    simp only [Judg.sub, Expr.sub, Expr.sub_single, Expr.sub_double, Expr.sub_succ,
      lift_zero]
  case var h => exact e _ plain h
  case one => exact .one
  case star => exact .star
  case bit => exact .bit
  case lit => exact .lit
  case cond h1 h2 h3 h4 =>
    simp only [Judg.sub,Expr.sub_single,Expr.sub] at h2 h3
    have ah1 := (h1 (e.lift _ _))
    exact .cond ah1 (h2 e) (h3 e) (h4 e)
  case sigma h1 h2 => exact .sigma (h1 e) (h2 (e.lift _ _))
  case pair h1 h2 h3 h4 =>
    simp only [Judg.sub,Expr.sub_single] at h4
    exact .pair (h1 e) (h2 (e.lift _ _)) (h3 e) (h4 e)
  case fst h1 => exact .fst (h1 e)
  case snd h1 => exact .snd (h1 e)
  case path h1 h2 h3 => exact .path (h1 e) (h2 e) (h3 e)
  case refl h1 h2 => exact .refl (h1 e) (h2 e)
  case ind h1 h2 h3 h4 h5 h6 =>
    simp only [Judg.sub,Expr.sub_double,Expr.sub] at h4
    exact .ind (h1 e) (h2 e) (h3 (e.paths _ _)) (h4 e) (h5 e) (h6 e)
  case pi h1 h2 => exact .pi (h1 (e.lock _)) (h2 (e.lift _ _))
  case lam h1 h2 h3 =>
    exact .lam (h1 (e.lock _)) (h2 (e.lift _ _)) (h3 (e.lift _ _))
  case ap h1 h2 => exact .ap (h1 e) (h2 (e.lock _))
  case box h1 => exact .box (h1 (e.lock _))
  case intro h1 => exact .intro (h1 (e.lock _))
  case letMod h1 h2 h3 h4 =>
    have ah2 := (h2 (e.lift _ _))
    have ah3 := (h3 (e.lift _ _))
    rw [Judg.sub,motive_sub] at ah3
    exact .letMod (h1 (e.lock _)) ah2 ah3 (h4 (e.lock _))
  case eqRefl h1 => exact .eqRefl (h1 e)
  case eqSymm h1 => exact .eqSymm (h1 e)
  case eqTrans h1 h2 => exact .eqTrans (h1 e) (h2 e)
  case tyRefl h1 => exact .tyRefl (h1 e)
  case tySymm h1 => exact .tySymm (h1 e)
  case tyTrans h1 h2 => exact .tyTrans (h1 e) (h2 e)
  case conv h1 h2 => exact .conv (h1 e) (h2 e)
  case eqConv h1 h2 => exact .eqConv (h1 e) (h2 e)
  case tyCong h1 h2 => exact .tyCong (h1 (e.lock _)) (h2 (e.lift _ _))
  case congr h1 h2 => exact .congr (h1 (e.lock _)) (h2 (e.lift _ _))
  case piCong h1 h2 h3 =>
    exact .piCong (h1 (e.lock _)) (h2 (e.lift _ _)) (h3 (e.lift _ _))
  case sigmaCong h1 h2 h3 =>
    exact .sigmaCong (h1 e) (h2 (e.lift _ _)) (h3 (e.lift _ _))
  case boxCong h1 => exact .boxCong (h1 (e.lock _))
  case lamCong h1 h2 h3 =>
    exact .lamCong (h1 (e.lock _)) (h2 (e.lift _ _)) (h3 (e.lift _ _))
  case beta h1 h2 h3 h4 =>
    exact .beta (h1 (e.lock _)) (h2 (e.lift _ _)) (h3 (e.lift _ _)) (h4 (e.lock _))
  case eta h1 h2 h3 => exact .eta (h1 (e.lock _)) (h2 (e.lift _ _)) (h3 e)
  case letBeta h1 h2 h3 h4 =>
    have ah2 := (h2 (e.lift _ _))
    have ah3 := (h3 (e.lift _ _))
    rw [Judg.sub,motive_sub] at ah3
    exact .letBeta (h1 (e.lock _)) ah2 ah3 (h4 (e.lock _))
  case indBeta h1 h2 h3 h4 =>
    simp only [Judg.sub,Expr.sub_double,Expr.sub] at h4
    exact .indBeta (h1 e) (h2 e) (h3 (e.paths _ _)) (h4 e)
  case fstBeta h1 h2 h3 h4 =>
    simp only [Judg.sub,Expr.sub_single] at h4
    exact .fstBeta (h1 e) (h2 (e.lift _ _)) (h3 e) (h4 e)
  case sndBeta h1 h2 h3 h4 =>
    simp only [Judg.sub,Expr.sub_single] at h4
    exact .sndBeta (h1 e) (h2 (e.lift _ _)) (h3 e) (h4 e)
  case pairEta h1 => exact .pairEta (h1 e)
  case condTrue h1 h2 h3 =>
    simp only [Judg.sub,Expr.sub_single,Expr.sub] at h2 h3
    have ah1 := (h1 (e.lift _ _))
    exact .condTrue ah1 (h2 e) (h3 e)
  case condFalse h1 h2 h3 =>
    simp only [Judg.sub,Expr.sub_single,Expr.sub] at h2 h3
    have ah1 := (h1 (e.lift _ _))
    exact .condFalse ah1 (h2 e) (h3 e)
  case modPath h1 h2 h3 h4 =>
    exact .modPath (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case unmodPath h1 h2 h3 h4 =>
    exact .unmodPath (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case sect h1 h2 h3 h4 =>
    exact .sect (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case retr h1 h2 h3 h4 =>
    exact .retr (h1 (e.lock _)) (h2 (e.lock _)) (h3 (e.lock _)) (h4 e)
  case modBeta h1 h2 => exact .modBeta (h1 (e.lock _)) (h2 (e.lock _))

theorem SubOK.comp {s : Subst m n} {r : Subst l m} (e : SubOK Γ Δ s) (d : SubOK Δ Θ r) :
    SubOK Γ Θ (fun i => (r i).sub s) := by
  intro i ρ h
  simpa only [Judg.sub,Expr.sub_sub] using (d i ρ h).sub (e.lock ρ)

end RSTT.LICS
