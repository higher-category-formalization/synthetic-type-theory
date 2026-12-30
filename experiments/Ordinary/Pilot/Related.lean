import Pilot.Regularity

/-!
Two typed assignments are compared in the left types. Quantification
over a change of face assumptions is needed for the branches of glue.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m k l : Nat} {B U : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {Ω : Ctx n k}
  {σ τ : Sub n m l} {μ ν : Sub n l k} {A C : Ty n m} {a b : Tm n m}
  {P Q : Ty n (m+1)}

/-- Keep the point context fixed while changing the face assumptions. -/
structure Faces (B U : Base n) : Prop where
  cube : B.cube = U.cube
  map : MapB B U Point.var

def D.onFaces {z : J n m} (d : D B Γ z) (h : Faces B U) : D U Γ z := by
  have t := d.rebase h.map
  rw [Ctx.ps_id, J.ps_id] at t
  exact t

theorem Faces.form {p : Tope sig n} (h : Faces B U) (f : Form B.cube p) : Form U.cube p :=
  h.cube ▸ f

theorem Faces.holds {p : Tope sig n} (h : Faces B U) (f : Holds B p) : Holds U p := by
  have r := h.map.holds f
  rw [Tope.subst_id] at r
  exact r

theorem Faces.add {p : Tope sig n} (h : Faces B U) (f : Form B.cube p) :
    Faces (B.add p) (U.add p) := by
  have t := h.map.add f
  rw [Tope.subst_id] at t
  exact ⟨h.cube, t⟩

theorem Faces.id (w : D B Γ .ctx) : Faces B B := by
  refine ⟨rfl, .id _ , w.wf, ?_⟩
  intro p i
  rw [Tope.subst_id]
  exact Entails.hyp w.wf i

structure Related (B : Base n) (Γ : Ctx n m) (U : Base n) (Θ : Ctx n l)
    (σ τ : Sub n m l) where
  faces : Faces B U
  left : Fits U Γ Θ σ
  right : Fits U Γ Θ τ
  vars : ∀ i, D U Θ (.eq (σ i) (τ i) ((Γ.lookup i).sub σ))

def Related.lhs {z : J n m} (h : Related B Γ U Θ σ τ) (d : D B Γ z) :
    D U Θ (z.sub σ) := (d.onFaces h.faces).replace h.left

def Related.rhs {z : J n m} (h : Related B Γ U Θ σ τ) (d : D B Γ z) :
    D U Θ (z.sub τ) := (d.onFaces h.faces).replace h.right

def Related.add {p : Tope sig n} (h : Related B Γ U Θ σ τ) (f : Form B.cube p) :
    Related (B.add p) Γ (U.add p) Θ σ τ :=
  ⟨h.faces.add f, h.left.add (h.faces.form f), h.right.add (h.faces.form f),
    fun i => (h.vars i).addHyp h.left.target (h.faces.form f)⟩

def Related.tail {σ τ : Sub n (m+1) l} (h : Related B (Γ.snoc A) U Θ σ τ) :
    Related B Γ U Θ (fun i => σ i.succ) (fun i => τ i.succ) where
  faces := h.faces
  left := h.left.tail
  right := h.right.tail
  vars i := by
    have t := h.vars i.succ
    change D _ _ (.eq _ _ (((Γ.lookup i).sub Sub.shift).sub σ)) at t
    rw [Ty.sub_comp] at t
    exact t

def Related.lift (h : Related B Γ U Θ σ τ) (e : D U Θ (.te (A.sub σ) (A.sub τ))) :
    Related B (Γ.snoc A) U (Θ.snoc (A.sub σ)) (Sub.lift σ) (Sub.lift τ) := by
  let f := e.regular.out.1
  let w := D.snoc h.left.target f
  refine ⟨h.faces, h.left.lift w (.tyRefl f), h.right.lift w e, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change D _ _ (.eq (.var 0) (.var 0) ((A.sub Sub.shift).sub (Sub.lift σ)))
    rw [Ty.sub_comp _ Sub.shift, Sub.shift_lift, ← Ty.sub_comp]
    exact .refl (.var w 0)
  | succ i =>
    change D _ _ (.eq (Sub.lift σ i.succ) (Sub.lift τ i.succ)
      (((Γ.lookup i).sub Sub.shift).sub (Sub.lift σ)))
    rw [Sub.lift_succ, Sub.lift_succ, Ty.sub_comp _ Sub.shift, Sub.shift_lift, ← Ty.sub_comp]
    exact (h.vars i).weaken w

def Related.single (w : D B Γ .ctx) (e : D B Γ (.eq a b A)) :
    Related B (Γ.snoc A) B Γ (Sub.one a) (Sub.one b) where
  faces := .id w
  left := .one w e.regular.out.2.1
  right := .one w e.regular.out.2.2
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change D _ _ (.eq a b ((A.sub Sub.shift).sub (Sub.one a)))
      rw [Ty.sub_comp _ Sub.shift]
      change D _ _ (.eq a b (A.sub Tm.var))
      rw [Ty.sub_id]
      exact e
    | succ i =>
      change D _ _ (.eq (.var i) (.var i) (((Γ.lookup i).sub Sub.shift).sub (Sub.one a)))
      rw [Ty.sub_comp _ Sub.shift]
      change D _ _ (.eq _ _ ((Γ.lookup i).sub Tm.var))
      rw [Ty.sub_id]
      exact .refl (.var w i)

def Fits.compose (h : Fits B Γ Θ σ) (r : Faces B U) (g : Fits U Θ Ω μ) :
    Fits U Γ Ω (Sub.comp σ μ) where
  target := g.target
  vars i := by
    rw [← Ty.sub_comp]
    exact ((h.vars i).onFaces r).replace g

/-- A typed assignment whose images respect every related pair. -/
structure Stable (B : Base n) (Γ : Ctx n m) (Θ : Ctx n l) (σ : Sub n m l) where
  fit : Fits B Γ Θ σ
  images : ∀ {k} {U : Base n} {Ω : Ctx n k} {μ ν : Sub n l k},
    Related B Θ U Ω μ ν → ∀ i, D U Ω (.eq ((σ i).sub μ) ((σ i).sub ν)
      (((Γ.lookup i).sub σ).sub μ))

def Stable.pull (f : Stable B Γ Θ σ) (h : Related B Θ U Ω μ ν) :
    Related B Γ U Ω (Sub.comp σ μ) (Sub.comp σ ν) where
  faces := h.faces
  left := f.fit.compose h.faces h.left
  right := f.fit.compose h.faces h.right
  vars i := by
    rw [← Ty.sub_comp]
    exact f.images h i

def Stable.under (f : Stable B Γ Θ σ) (d : D B Γ (.ty A)) :
    Stable B (Γ.snoc A) (Θ.snoc (A.sub σ)) (Sub.lift σ) where
  fit :=
    let a := d.replace f.fit
    f.fit.lift (.snoc f.fit.target a) (.tyRefl a)
  images := by
    intro k U Ω μ ν h i
    cases i using Fin.cases with
    | zero =>
      change D _ _ (.eq _ _ (((A.sub Sub.shift).sub (Sub.lift σ)).sub μ))
      rw [Ty.sub_comp _ Sub.shift, Sub.shift_lift, ← Ty.sub_comp]
      exact h.vars 0
    | succ i =>
      change D _ _ (.eq (((σ i).ren Fin.succ).sub μ) (((σ i).ren Fin.succ).sub ν)
        ((((Γ.lookup i).sub Sub.shift).sub (Sub.lift σ)).sub μ))
      rw [Tm.ren_sub, Tm.ren_sub, Ty.sub_comp _ Sub.shift, Sub.shift_lift, ← Ty.sub_comp, Ty.sub_comp]
      exact f.images h.tail i

def Stable.shift (w : D B (Γ.snoc A) .ctx) : Stable B Γ (Γ.snoc A) Sub.shift :=
  ⟨.shift w, fun h i => h.vars i.succ⟩

def Stable.identity {Λ : Ctx n m} (f : Fits B Γ Λ Tm.var)
    (e : ∀ i, D B Λ (.te (Λ.lookup i) (Γ.lookup i))) : Stable B Γ Λ Tm.var where
  fit := f
  images h i := by
    rw [Ty.sub_id]
    exact .eqConv (h.vars i) (h.lhs (e i))

def Respects (B : Base n) (Γ : Ctx n m) (a : Tm n m) (A : Ty n m) : Type :=
  ∀ {l} {U : Base n} {Θ : Ctx n l} {σ τ : Sub n m l}, Related B Γ U Θ σ τ →
    D U Θ (.eq (a.sub σ) (a.sub τ) (A.sub σ))

def Stable.one (x : D B Γ (.tm a A)) (r : Respects B Γ a A) :
    Stable B (Γ.snoc A) Γ (Sub.one a) where
  fit := .one x.regular.ctx x
  images := by
    intro k U Ω μ ν h i
    cases i using Fin.cases with
    | zero =>
      change D _ _ (.eq _ _ (((A.sub Sub.shift).sub (Sub.one a)).sub μ))
      rw [Ty.sub_comp _ Sub.shift]
      change D _ _ (.eq _ _ ((A.sub Tm.var).sub μ))
      rw [Ty.sub_id]
      exact r h
    | succ i =>
      change D _ _ (.eq _ _ ((((Γ.lookup i).sub Sub.shift).sub (Sub.one a)).sub μ))
      rw [Ty.sub_comp _ Sub.shift]
      change D _ _ (.eq _ _ (((Γ.lookup i).sub Tm.var).sub μ))
      rw [Ty.sub_id]
      exact h.vars i

end Pilot
