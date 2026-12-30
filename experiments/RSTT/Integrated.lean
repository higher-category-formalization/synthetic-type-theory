import Std

/-!
RS v5, pp. 9–10. A schematic dependent fragment for the interaction of
(2.2) and (*). All points are variables of one sort. A face Φ labels
points by equality classes. Only the kernel of Φ is used as point equality.
The fresh point in Φ.up is unconstrained.

F(p) is a type and G(p,x) is a type for x : F(p), with section c(p,x).
Annotations give genuine mutual recursion between types and terms.
-/
namespace Proto.Integrated

abbrev Face (n : Nat) := Fin n → Fin n
def Face.up (Φ : Face n) : Face (n+1) :=
  Fin.cases 0 (fun i => (Φ i).succ)

mutual
  inductive Ty (n m : Nat) where
    | f (p : Fin n)
    | g (p : Fin n) (x : Tm n m)
  inductive Tm (n m : Nat) where
    | var (i : Fin m)
    | c (p : Fin n) (x : Tm n m)
    | ann (a : Tm n m) (A : Ty n m)
end

structure Sub (n m k l : Nat) where
  pt : Fin n → Fin k
  tm : Fin m → Tm k l

mutual
  def Ty.sub (s : Sub n m k l) : Ty n m → Ty k l
    | .f p => .f (s.pt p)
    | .g p x => .g (s.pt p) (x.sub s)
  def Tm.sub (s : Sub n m k l) : Tm n m → Tm k l
    | .var i => s.tm i
    | .c p x => .c (s.pt p) (x.sub s)
    | .ann a A => .ann (a.sub s) (A.sub s)
end

namespace Sub
def points (ρ : Fin n → Fin k) : Sub n m k m := ⟨ρ, .var⟩
def shift : Sub n m n (m+1) := ⟨id, fun i => .var i.succ⟩
def single (a : Tm n m) : Sub n (m+1) n m := ⟨id, Fin.cases a .var⟩
def comp (s : Sub n m k l) (r : Sub k l i j) : Sub n m i j :=
  ⟨r.pt ∘ s.pt, fun x => (s.tm x).sub r⟩
def lift (s : Sub n m k l) : Sub n (m+1) k (l+1) :=
  ⟨s.pt, Fin.cases (.var 0) (fun x => (s.tm x).sub shift)⟩
def under (s : Sub n m k l) : (d : Nat) → Sub n (m+d) k (l+d)
  | 0 => s
  | d+1 => (s.under d).lift
end Sub

mutual
  theorem Ty.comp (A : Ty n m) (s : Sub n m k l) (r : Sub k l i j) :
      (A.sub s).sub r = A.sub (s.comp r) := by
    cases A with
    | f => rfl
    | g _ x => simp only [Ty.sub, Tm.comp x s r]; rfl
  theorem Tm.comp (a : Tm n m) (s : Sub n m k l) (r : Sub k l i j) :
      (a.sub s).sub r = a.sub (s.comp r) := by
    cases a with
    | var => rfl
    | c _ x => simp only [Tm.sub, Tm.comp x s r]; rfl
    | ann t A => simp only [Tm.sub, Tm.comp t s r, Ty.comp A s r]
end

mutual
  theorem Ty.ident (A : Ty n m) : A.sub (.points id) = A := by
    cases A with
    | f => rfl
    | g _ x => simp only [Ty.sub, Tm.ident x]; rfl
  theorem Tm.ident (a : Tm n m) : a.sub (.points id) = a := by
    cases a with
    | var => rfl
    | c _ x => simp only [Tm.sub, Tm.ident x]; rfl
    | ann t A => simp only [Tm.sub, Tm.ident t, Ty.ident A]
end

theorem Ty.shift_lift (A : Ty n m) (s : Sub n m k l) :
    (A.sub .shift).sub s.lift = (A.sub s).sub .shift := by
  rw [Ty.comp, Ty.comp]; rfl

theorem Ty.shift_single (A : Ty n m) (a : Tm n m) :
    (A.sub .shift).sub (.single a) = A := by
  rw [Ty.comp]
  exact A.ident

-- Conversion in this fragment only identifies point labels structurally.
def Conv (Φ : Face n) (A B : Ty n m) :=
  A.sub (.points Φ) = B.sub (.points Φ)

def Respects (Φ : Face n) (Ψ : Face k) (ρ : Fin n → Fin k) :=
  ∃ h : Fin n → Fin k, Ψ ∘ ρ = h ∘ Φ

theorem Conv.sub {Φ : Face n} {Ψ : Face k} {A B : Ty n m}
    (e : Conv Φ A B) (s : Sub n m k l) (h : Respects Φ Ψ s.pt) :
    Conv Ψ (A.sub s) (B.sub s) := by
  obtain ⟨f, hf⟩ := h
  let t : Sub n m k l := ⟨f, fun x => (s.tm x).sub (.points Ψ)⟩
  have eq : s.comp (.points Ψ) = (Sub.points Φ).comp t := by
    exact congrArg (fun g => Sub.mk g t.tm) hf
  unfold Conv at *
  rw [Ty.comp, Ty.comp, eq, ← Ty.comp, ← Ty.comp, e]

theorem Conv.points (A : Ty n m) {Ψ : Face k} {ρ τ : Fin n → Fin k}
    (eq : Ψ ∘ ρ = Ψ ∘ τ) : Conv Ψ (A.sub (.points ρ)) (A.sub (.points τ)) := by
  unfold Conv
  rw [Ty.comp, Ty.comp]
  change A.sub (.points (Ψ ∘ ρ)) = A.sub (.points (Ψ ∘ τ))
  rw [eq]

inductive Ctx (n : Nat) : Nat → Type where
  | nil : Ctx n 0
  | snoc : Ctx n m → Ty n m → Ctx n (m+1)

def Ctx.lookup : Ctx n m → Fin m → Ty n m
  | .nil => Fin.elim0
  | .snoc Γ A => Fin.cases (A.sub .shift) (fun i => (Γ.lookup i).sub .shift)

def Ctx.points (ρ : Fin n → Fin k) : Ctx n m → Ctx k m
  | .nil => .nil
  | .snoc Γ A => .snoc (Γ.points ρ) (A.sub (.points ρ))

inductive J (n m : Nat) where
  | ty (A : Ty n m)
  | tm (a : Tm n m) (A : Ty n m)

def J.sub (s : Sub n m k l) : J n m → J k l
  | .ty A => .ty (A.sub s)
  | .tm a A => .tm (a.sub s) (A.sub s)

-- Local derivations are relative to a context. Its validity is checked separately.
inductive D (Φ : Face n) (Γ : Ctx n m) : J n m → Type where
  | f (p) : D Φ Γ (.ty (.f p))
  | g : D Φ Γ (.tm a (.f p)) → D Φ Γ (.ty (.g p a))
  | var (i) : D Φ Γ (.tm (.var i) (Γ.lookup i))
  | c : D Φ Γ (.tm a (.f p)) → D Φ Γ (.tm (.c p a) (.g p a))
  | ann : D Φ Γ (.tm a A) → D Φ Γ (.tm (.ann a A) A)
  | conv : D Φ Γ (.tm a A) → D Φ Γ (.ty B) → Conv Φ A B → D Φ Γ (.tm a B)

inductive WF (Φ : Face n) : {m : Nat} → Ctx n m → Type where
  | nil : WF Φ .nil
  | snoc : WF Φ Γ → D Φ Γ (.ty A) → WF Φ (.snoc Γ A)

section Structural
variable {Φ : Face n} {Ψ : Face k} {Γ : Ctx n m} {Δ : Ctx k l}
  {s : Sub n m k l} {A B : Ty n m} {a b : Tm n m}

structure Fits (Φ : Face n) (Γ : Ctx n m) (Ψ : Face k) (Δ : Ctx k l)
    (s : Sub n m k l) where
  resp : Respects Φ Ψ s.pt
  vars : ∀ i, D Ψ Δ (.tm (s.tm i) ((Γ.lookup i).sub s))

def D.reindex (h : Fits Φ Γ Ψ Δ s) {j : J n m} : D Φ Γ j → D Ψ Δ (j.sub s)
  | .f p => .f (s.pt p)
  | .g d => .g (d.reindex h)
  | .var i => h.vars i
  | .c d => .c (d.reindex h)
  | .ann d => .ann (d.reindex h)
  | .conv d t e => .conv (d.reindex h) (t.reindex h) (e.sub s h.resp)

def Fits.shift (B : Ty n m) : Fits Φ Γ Φ (.snoc Γ B) .shift :=
  ⟨⟨id, rfl⟩, fun i => .var i.succ⟩

def WF.lookup {m : Nat} {Γ : Ctx n m} : WF Φ Γ → (i : Fin m) → D Φ Γ (.ty (Γ.lookup i))
  | .nil, i => Fin.elim0 i
  | .snoc w t, i => Fin.cases
      (t.reindex (.shift _))
      (fun j => (w.lookup j).reindex (.shift _)) i

def D.formation (w : WF Φ Γ) {a : Tm n m} {A : Ty n m} : D Φ Γ (.tm a A) → D Φ Γ (.ty A)
  | .var i => w.lookup i
  | .c d => .g d
  | .ann d => d.formation w
  | .conv _ t _ => t

-- Extending a fit allows a convertible declaration in the target. This is
-- the step needed for the right side of (2.2) in the left-hand context.
def Fits.lift (h : Fits Φ Γ Ψ Δ s) (t : D Φ Γ (.ty A))
    {B' : Ty k l} (e : Conv Ψ B' (A.sub s)) :
    Fits Φ (.snoc Γ A) Ψ (.snoc Δ B') s.lift where
  resp := h.resp
  vars := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change D Ψ _ (.tm (.var 0) ((A.sub .shift).sub s.lift))
      rw [Ty.shift_lift]
      have u : D Ψ Δ (.ty (A.sub s)) := t.reindex h
      exact .conv (.var 0) (u.reindex (.shift B')) (e.sub .shift ⟨id, rfl⟩)
    | succ i =>
      change D Ψ _ (.tm ((s.tm i).sub .shift) (((Γ.lookup i).sub .shift).sub s.lift))
      rw [Ty.shift_lift]
      exact (h.vars i).reindex (.shift B')

def Fits.single (ha : D Φ Γ (.tm a A)) : Fits Φ (.snoc Γ A) Φ Γ (.single a) where
  resp := ⟨id, rfl⟩
  vars := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change D Φ Γ (.tm a ((A.sub .shift).sub (.single a)))
      rw [Ty.shift_single]
      exact ha
    | succ i =>
      change D Φ Γ (.tm (.var i) (((Γ.lookup i).sub .shift).sub (.single a)))
      rw [Ty.shift_single]
      exact .var i

theorem Sub.lift_points (ρ : Fin n → Fin k) :
    (points (m := m) ρ).lift = points (m := m+1) ρ := by
  unfold lift points
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

-- Even the substitution τ can land in Γ[ρ], provided the images agree
-- on point labels. The declaration types are compared one at a time.
def WF.cross {ρ τ : Fin n → Fin k} (h : Respects Φ Ψ τ) (e : Ψ ∘ ρ = Ψ ∘ τ)
    {m : Nat} {Γ : Ctx n m} :
    WF Φ Γ → Fits Φ Γ Ψ (Γ.points ρ) (.points τ)
  | .nil => ⟨h, fun i => Fin.elim0 i⟩
  | .snoc w t => by
    have u := (w.cross h e).lift t (Conv.points _ e)
    rw [Sub.lift_points] at u
    exact u

def WF.points {ρ : Fin n → Fin k} (h : Respects Φ Ψ ρ) {m : Nat} {Γ : Ctx n m} :
    WF Φ Γ → WF Ψ (Γ.points ρ)
  | .nil => .nil
  | .snoc w t => .snoc (w.points h) (t.reindex (w.cross (ρ := ρ) h rfl))

inductive Suffix (n m : Nat) : Nat → Type where
  | nil : Suffix n m 0
  | snoc : Suffix n m d → Ty n (m+d) → Suffix n m (d+1)

def Suffix.append (Γ : Ctx n m) : Suffix n m d → Ctx n (m+d)
  | .nil => Γ
  | .snoc T A => (T.append Γ).snoc A

def Suffix.sub (s : Sub n m k l) : Suffix n m d → Suffix k l d
  | .nil => .nil
  | .snoc (d := j) T A => .snoc (T.sub s) (A.sub (s.under j))

def WF.openSnoc : WF Φ (Γ.snoc A) → WF Φ Γ × D Φ Γ (.ty A)
  | .snoc w t => (w, t)

def Suffix.baseWF {d : Nat} : (T : Suffix n m d) → WF Φ (T.append Γ) → WF Φ Γ
  | .nil, w => w
  | .snoc T _, w => T.baseWF w.openSnoc.1

-- Full dependent suffix, arbitrary length. This needs no equality derivation.
def Suffix.reindex (fit : Fits Φ Γ Ψ Δ s) (target : WF Ψ Δ) {d : Nat} :
    (T : Suffix n m d) → WF Φ (T.append Γ) →
    WF Ψ ((T.sub s).append Δ) ×
    Fits Φ (T.append Γ) Ψ ((T.sub s).append Δ) (s.under d)
  | .nil, _ => (target, fit)
  | .snoc T _, w =>
    let prev := w.openSnoc
    let ih := T.reindex fit target prev.1
    (.snoc ih.1 (prev.2.reindex ih.2), ih.2.lift prev.2 rfl)

def atPt (p : Fin n) : Fin (n+1) → Fin n := Fin.cases p id

theorem atPt.resp (Φ : Face n) (p : Fin n) : Respects Φ.up Φ (atPt p) := by
  refine ⟨atPt (Φ p), ?_⟩
  funext i
  cases i using Fin.cases <;> rfl

theorem atPt.agree {p q : Fin n} (h : Φ p = Φ q) : Φ ∘ atPt p = Φ ∘ atPt q := by
  funext i
  cases i using Fin.cases
  · exact h
  · rfl

end Structural

-- Equality proofs have only *input* typing/formation premises. In particular,
-- no output typing is smuggled into point or star.
inductive EqD (Φ : Face n) :
    {m : Nat} → Ctx n m → Tm n m → Tm n m → Ty n m → Type where
  | refl : WF Φ Γ → D Φ Γ (.tm a A) → EqD Φ Γ a a A
  | symm : EqD Φ Γ a b A → EqD Φ Γ b a A
  | trans : EqD Φ Γ a b A → EqD Φ Γ b c A → EqD Φ Γ a c A
  /-- (2.2) uses only the left specialization of the context and type. -/
  | point {p q : Fin n} {X : Ctx (n+1) m} {u : Tm (n+1) m} {U : Ty (n+1) m}
      (eq : Φ p = Φ q) (w : WF Φ.up X) (d : D Φ.up X (.tm u U)) :
      EqD Φ (X.points (atPt p)) (u.sub (.points (atPt p)))
        (u.sub (.points (atPt q))) (U.sub (.points (atPt p)))
  /-- Primitive (*), v5 with the reading b'[a/x] on the right. -/
  | star {X : Ctx n m} {A : Ty n m} {a : Tm n m}
      (T : Suffix n (m+1) d) {b b' : Tm n (m+1+d)} {B : Ty n (m+1+d)}
      (ha : D Φ X (.tm a A))
      (e : EqD Φ (T.append (X.snoc A)) b b' B) :
      EqD Φ ((T.sub (.single a)).append X)
        (b.sub ((Sub.single a).under d)) (b'.sub ((Sub.single a).under d))
        (B.sub ((Sub.single a).under d))

structure Regular (Φ : Face n) (Γ : Ctx n m) (a b : Tm n m) (A : Ty n m) where
  ctx : WF Φ Γ
  ty : D Φ Γ (.ty A)
  lhs : D Φ Γ (.tm a A)
  rhs : D Φ Γ (.tm b A)

def EqD.regular {Φ : Face n} {m : Nat} {Γ : Ctx n m} {a b : Tm n m} {A : Ty n m} :
    EqD Φ Γ a b A → Regular Φ Γ a b A
  | .refl w d => ⟨w, d.formation w, d, d⟩
  | .symm e =>
    let r := e.regular
    ⟨r.ctx, r.ty, r.rhs, r.lhs⟩
  | .trans e f =>
    let r := e.regular
    ⟨r.ctx, r.ty, r.lhs, f.regular.rhs⟩
  | .point (p := p) (q := q) (U := U) eq w t =>
    let l := atPt.resp Φ p
    let r := atPt.resp Φ q
    let h := atPt.agree eq
    let fitL := w.cross (ρ := atPt p) l rfl
    let fitR := w.cross r h
    let ty := (t.formation w).reindex fitL
    ⟨w.points l, ty, t.reindex fitL, .conv (t.reindex fitR) ty (Conv.points U h.symm)⟩
  | .star T ha e =>
    let r := e.regular
    let w := (T.baseWF r.ctx).openSnoc.1
    let u := T.reindex (.single ha) w r.ctx
    ⟨u.1, r.ty.reindex u.2, r.lhs.reindex u.2, r.rhs.reindex u.2⟩

theorem EqD.regularity (e : EqD Φ Γ a b A) : Nonempty (Regular Φ Γ a b A) :=
  ⟨e.regular⟩

namespace Example

-- Ambient s,t are syntactically distinct but equal on the face.
abbrev s : Fin 2 := 0
abbrev t : Fin 2 := 1
def face : Face 2 := fun _ => 0
abbrev u : Fin 3 := 0

-- w : F(s), x : F(u), y : G(u,x). In the fresh scope, s has index 1.
def generic : Ctx 3 3 :=
  ((Ctx.nil.snoc (.f s.succ)).snoc (.f u)).snoc (.g u (.var 0))

def genericWF : WF face.up generic :=
  .snoc (.snoc (.snoc .nil (.f s.succ)) (.f u)) (.g (.var 0))

def sectionAt (p : Fin n) (v : Fin m) : Tm n m :=
  .ann (.c p (.var v)) (.g p (.var v))

def premise : D face.up generic (.tm (sectionAt u 1) (.g u (.var 1))) :=
  .ann (.c (.var 1))

def base : Ctx 2 1 := .snoc .nil (.f s)
def tail : Suffix 2 2 1 := .snoc .nil (.g s (.var 0))

-- (2.2). Its RHS comes from the t-context but has to type in the s-context.
def step1 : EqD face (tail.append (base.snoc (.f s)))
    (sectionAt s 1) (sectionAt t 1) (.g s (.var 1)) :=
  .point (p := s) (q := t) rfl genericWF premise

-- (*) substitutes w for x. The remaining y now depends on w.
def step2 : EqD face (base.snoc (.g s (.var 0)))
    (sectionAt s 1) (sectionAt t 1) (.g s (.var 1)) :=
  .star tail (.var 0) step1

-- Second (*) discharges y by the section at w, leaving w alone.
def step3 : EqD face base (sectionAt s 0) (sectionAt t 0) (.g s (.var 0)) :=
  EqD.star (X := base) (a := .c s (.var 0)) (A := .g s (.var 0))
    .nil (.c (.var 0)) step2

example : WF face (base.snoc (.g s (.var 0))) := step2.regular.ctx
example : D face base (.ty (.g s (.var 0))) := step3.regular.ty
example : D face base (.tm (sectionAt t 0) (.g s (.var 0))) := step3.regular.rhs

-- Distinct raw terms and distinct result types. Conversion depends on Φ.
example : sectionAt s (0 : Fin 1) ≠ sectionAt t 0 := by
  intro h
  cases h
example : ¬ Conv (id : Face 2) (.f s : Ty 2 1) (.f t) := by
  intro h
  change (Ty.f s : Ty 2 1) = Ty.f t at h
  cases h

-- No term over the original prefix w : F(s) supplies x : F(u).
-- Check this in the very same calculus, including annotation and conversion.
abbrev original : Ctx 3 1 := Ctx.nil.snoc (.f s.succ)

def oldLabel : Ty 3 1 → Prop
  | .f p => p ≠ u
  | .g _ _ => True

def invariant : J 3 1 → Prop
  | .ty _ => True
  | .tm _ A => oldLabel (A.sub (.points face.up))

theorem originalInvariant {j : J 3 1} (d : D face.up original j) : invariant j := by
  induction d with
  | f | g | c => exact True.intro
  | var i =>
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    change (1 : Fin 3) ≠ 0
    decide
  | ann _ ih => exact ih
  | conv _ _ h ih _ =>
    unfold Conv at h
    simp only [invariant] at ih ⊢
    rw [← h]
    exact ih

theorem noLift (a : Tm 3 1) : ¬ Nonempty (D face.up original (.tm a (.f u))) := by
  rintro ⟨d⟩
  have bad : u ≠ u := originalInvariant d
  exact bad rfl

end Example
end Proto.Integrated
