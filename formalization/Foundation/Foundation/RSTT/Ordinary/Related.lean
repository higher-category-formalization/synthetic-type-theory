import Foundation.RSTT.Ordinary.Regularity

/-!
Two typed assignments are compared in the left types. Quantification
over a change of face assumptions is needed for the branches of glue.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m k l : Nat} {B U : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {μ ν : TSub S n l k} {A C : Ty S n m} {a b : Tm S n m}
  {P Q : Ty S n (m+1)}

/-- Keep the point context fixed while changing the face assumptions. -/
structure Faces (B U : Base T n) where
  cube : B.cube = U.cube
  map : BaseMap B U Point.var

def Derivation.onFaces {z : Judgment S n m} (d : Derivation B Γ z) (h : Faces B U) : Derivation U Γ z := by
  have t := d.rebase h.map
  rw [Ctx.ps_id, Judgment.ps_id] at t
  exact t

theorem Faces.form {p : Tope S n} (h : Faces B U) (f : Form B.cube p) : Form U.cube p :=
  h.cube ▸ f

def Faces.holds {p : Tope S n} (h : Faces B U) (f : Holds B p) : Holds U p := by
  have r := h.map.holds f
  rw [Tope.subst_id] at r
  exact r

def Faces.add {p : Tope S n} (h : Faces B U) (f : Form B.cube p) :
    Faces (B.add p) (U.add p) := by
  have t := h.map.add f
  rw [Tope.subst_id] at t
  exact ⟨h.cube, t⟩

def Faces.id (w : Derivation B Γ .ctx) : Faces B B :=
  ⟨rfl, .id w.wf⟩

def Faces.comp {V : Base T n} (h : Faces B U) (k : Faces U V) : Faces B V :=
  ⟨h.cube.trans k.cube, h.map.comp k.map⟩

structure Related (B : Base T n) (Γ : Ctx S n m) (U : Base T n) (Θ : Ctx S n l)
    (σ τ : TSub S n m l) where
  faces : Faces B U
  left : TypedSubst U Γ Θ σ
  right : TypedSubst U Γ Θ τ
  vars : ∀ i, Derivation U Θ (.eq (σ i) (τ i) ((Γ.lookup i).sub σ))

def Related.lhs {z : Judgment S n m} (h : Related B Γ U Θ σ τ) (d : Derivation B Γ z) :
    Derivation U Θ (z.sub σ) := (d.onFaces h.faces).replace h.left

def Related.rhs {z : Judgment S n m} (h : Related B Γ U Θ σ τ) (d : Derivation B Γ z) :
    Derivation U Θ (z.sub τ) := (d.onFaces h.faces).replace h.right

def Related.add {p : Tope S n} (h : Related B Γ U Θ σ τ) (f : Form B.cube p) :
    Related (B.add p) Γ (U.add p) Θ σ τ :=
  ⟨h.faces.add f, h.left.add (h.faces.form f), h.right.add (h.faces.form f),
    fun i => (h.vars i).addHyp h.left.target (h.faces.form f)⟩

/-- Point weakening transports related ordinary assignments to the same
fresh shape. The new hypothesis is available on both sides. -/
def Faces.over {I : Cube S} (f : Faces B U) (ψ : Shape I) :
    Faces (B.over ψ) (U.over ψ) := by
  have t := f.map.over ψ
  rw [PSub.lift_id] at t
  exact ⟨congrArg (fun Ξ => CubeCtx.push Ξ I) f.cube, t⟩

def Related.over {I : Cube S} (h : Related B Γ U Θ σ τ) (ψ : Shape I) :
    Related (B.over ψ) (Γ.ps .weaken) (U.over ψ) (Θ.ps .weaken)
      (TSub.ps .weaken σ) (TSub.ps .weaken τ) where
  faces := h.faces.over ψ
  left := h.left.over ψ
  right := h.right.over ψ
  vars i := by
    rw [Ctx.lookup_ps, ← Ty.mixed]
    exact (h.vars i).rebase (.enter h.left.target.wf ψ)

def Related.tail {σ τ : TSub S n (m+1) l} (h : Related B (Γ.snoc A) U Θ σ τ) :
    Related B Γ U Θ (fun i => σ i.succ) (fun i => τ i.succ) where
  faces := h.faces
  left := h.left.tail
  right := h.right.tail
  vars i := by
    have t := h.vars i.succ
    change Derivation _ _ (.eq _ _ (((Γ.lookup i).sub TSub.shift).sub σ)) at t
    rw [Ty.sub_comp] at t
    exact t

def Related.lift (h : Related B Γ U Θ σ τ) (e : Derivation U Θ (.te (A.sub σ) (A.sub τ))) :
    Related B (Γ.snoc A) U (Θ.snoc (A.sub σ)) (TSub.lift σ) (TSub.lift τ) := by
  let f := e.regular.out.1
  let w := Derivation.snoc h.left.target f
  refine ⟨h.faces, h.left.lift w (.tyRefl f), h.right.lift w e, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change Derivation _ _ (.eq (.var 0) (.var 0) ((A.sub TSub.shift).sub (TSub.lift σ)))
    rw [Ty.sub_comp _ TSub.shift, TSub.shift_lift, ← Ty.sub_comp]
    exact .refl (.var w 0)
  | succ i =>
    change Derivation _ _ (.eq (TSub.lift σ i.succ) (TSub.lift τ i.succ)
      (((Γ.lookup i).sub TSub.shift).sub (TSub.lift σ)))
    rw [TSub.lift_succ, TSub.lift_succ, Ty.sub_comp _ TSub.shift, TSub.shift_lift, ← Ty.sub_comp]
    exact (h.vars i).weaken w

def Related.single (w : Derivation B Γ .ctx) (e : Derivation B Γ (.eq a b A)) :
    Related B (Γ.snoc A) B Γ (TSub.one a) (TSub.one b) where
  faces := .id w
  left := .one w e.regular.out.2.1
  right := .one w e.regular.out.2.2
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change Derivation _ _ (.eq a b ((A.sub TSub.shift).sub (TSub.one a)))
      rw [Ty.sub_comp _ TSub.shift]
      change Derivation _ _ (.eq a b (A.sub Tm.var))
      rw [Ty.sub_id]
      exact e
    | succ i =>
      change Derivation _ _ (.eq (.var i) (.var i) (((Γ.lookup i).sub TSub.shift).sub (TSub.one a)))
      rw [Ty.sub_comp _ TSub.shift]
      change Derivation _ _ (.eq _ _ ((Γ.lookup i).sub Tm.var))
      rw [Ty.sub_id]
      exact .refl (.var w i)

def TypedSubst.compose (h : TypedSubst B Γ Θ σ) (r : Faces B U) (g : TypedSubst U Θ Ω μ) :
    TypedSubst U Γ Ω (TSub.comp σ μ) where
  target := g.target
  vars i := by
    rw [← Ty.sub_comp]
    exact ((h.vars i).onFaces r).replace g

/-- A typed assignment whose images respect every related pair. -/
structure Stable (B : Base T n) (Γ : Ctx S n m) (Θ : Ctx S n l) (σ : TSub S n m l) where
  fit : TypedSubst B Γ Θ σ
  images : ∀ {k} {U : Base T n} {Ω : Ctx S n k} {μ ν : TSub S n l k},
    Related B Θ U Ω μ ν → ∀ i, Derivation U Ω (.eq ((σ i).sub μ) ((σ i).sub ν)
      (((Γ.lookup i).sub σ).sub μ))

def Stable.pull (f : Stable B Γ Θ σ) (h : Related B Θ U Ω μ ν) :
    Related B Γ U Ω (TSub.comp σ μ) (TSub.comp σ ν) where
  faces := h.faces
  left := f.fit.compose h.faces h.left
  right := f.fit.compose h.faces h.right
  vars i := by
    rw [← Ty.sub_comp]
    exact f.images h i

def Stable.under (f : Stable B Γ Θ σ) (d : Derivation B Γ (.ty A)) :
    Stable B (Γ.snoc A) (Θ.snoc (A.sub σ)) (TSub.lift σ) where
  fit :=
    let a := d.replace f.fit
    f.fit.lift (.snoc f.fit.target a) (.tyRefl a)
  images := by
    intro k U Ω μ ν h i
    cases i using Fin.cases with
    | zero =>
      change Derivation _ _ (.eq _ _ (((A.sub TSub.shift).sub (TSub.lift σ)).sub μ))
      rw [Ty.sub_comp _ TSub.shift, TSub.shift_lift, ← Ty.sub_comp]
      exact h.vars 0
    | succ i =>
      change Derivation _ _ (.eq (((σ i).ren Fin.succ).sub μ) (((σ i).ren Fin.succ).sub ν)
        ((((Γ.lookup i).sub TSub.shift).sub (TSub.lift σ)).sub μ))
      rw [Tm.ren_sub, Tm.ren_sub, Ty.sub_comp _ TSub.shift, TSub.shift_lift, ← Ty.sub_comp, Ty.sub_comp]
      exact f.images h.tail i

def Stable.shift (w : Derivation B (Γ.snoc A) .ctx) : Stable B Γ (Γ.snoc A) TSub.shift :=
  ⟨.shift w, fun h i => h.vars i.succ⟩

def Stable.identity {Λ : Ctx S n m} (f : TypedSubst B Γ Λ Tm.var)
    (e : ∀ i, Derivation B Λ (.te (Λ.lookup i) (Γ.lookup i))) : Stable B Γ Λ Tm.var where
  fit := f
  images h i := by
    rw [Ty.sub_id]
    exact .eqConv (h.vars i) (h.lhs (e i))

def Respects (B : Base T n) (Γ : Ctx S n m) (a : Tm S n m) (A : Ty S n m) : Type :=
  ∀ {l} {U : Base T n} {Θ : Ctx S n l} {σ τ : TSub S n m l}, Related B Γ U Θ σ τ →
    Derivation U Θ (.eq (a.sub σ) (a.sub τ) (A.sub σ))

def Stable.one (x : Derivation B Γ (.tm a A)) (r : Respects B Γ a A) :
    Stable B (Γ.snoc A) Γ (TSub.one a) where
  fit := .one x.regular.ctx x
  images := by
    intro k U Ω μ ν h i
    cases i using Fin.cases with
    | zero =>
      change Derivation _ _ (.eq _ _ (((A.sub TSub.shift).sub (TSub.one a)).sub μ))
      rw [Ty.sub_comp _ TSub.shift]
      change Derivation _ _ (.eq _ _ ((A.sub Tm.var).sub μ))
      rw [Ty.sub_id]
      exact r h
    | succ i =>
      change Derivation _ _ (.eq _ _ ((((Γ.lookup i).sub TSub.shift).sub (TSub.one a)).sub μ))
      rw [Ty.sub_comp _ TSub.shift]
      change Derivation _ _ (.eq _ _ (((Γ.lookup i).sub Tm.var).sub μ))
      rw [Ty.sub_id]
      exact h.vars i

end RSTT.Ordinary
