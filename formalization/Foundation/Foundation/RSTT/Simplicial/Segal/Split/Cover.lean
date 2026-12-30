import Foundation.RSTT.Simplicial.Segal.Anodyne
import Foundation.RSTT.Simplicial.PrismRetract
import Foundation.RSTT.Simplicial.Tetrahedron

/-!
# Iterated Figure 3 in the presence of ties

A leaf is reachable when its whole path of weak inequalities follows
on the current face. All reachable leaves must agree, including leaves
in different subtrees. No branch is given priority on an overlap.
-/
namespace RSTT.Simplicial.Segal.Split

variable {decls : List (Arity sig)}
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

abbrev D (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) := Deriv theory Ξ Φ
abbrev base (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) : Base (Language.mk theory decls) n := ⟨Ξ, Φ⟩

structure Faces (Ξ : CubeCtx sig n) (Φ Ψ : TopeCtx sig n) where
  wf : WF Ξ Ψ
  useAt : Deriv.Replacement theory Ξ Φ Ψ

namespace Faces

def id (h : WF Ξ Φ) : Faces Ξ Φ Φ := ⟨h, fun _ i a => .hyp i a⟩
def thenTo (i : Faces Ξ Φ Ψ) (j : Faces Ξ Ψ Ω) : Faces Ξ Φ Ω :=
  ⟨j.wf, fun _ k a => (i.useAt _ k a).bind j.useAt⟩

variable {r : Tope sig n}

def drop (i : Faces Ξ (r :: Φ) Ψ) : Faces Ξ Φ Ψ :=
  ⟨i.wf, fun _ k a => i.useAt _ (.there k) a⟩

def head (i : Faces Ξ Φ Ψ) (d : D Ξ Ψ r) : Faces Ξ (r :: Φ) Ψ :=
  ⟨i.wf, fun _ k a => match k with
    | .here => d
    | .there l => i.useAt _ l a⟩

def add (i : Faces Ξ Φ Ψ) (h : Form Ξ r) : Faces Ξ Φ (r :: Ψ) :=
  ⟨i.wf.cons h, fun _ k a => (i.useAt _ k a).weaken _⟩

def lift (i : Faces Ξ Φ Ψ) (h : Form Ξ r) : Faces Ξ (r :: Φ) (r :: Ψ) :=
  ⟨i.wf.cons h, i.useAt.lift _⟩

def map (i : Faces Ξ Φ Ψ) {j : Judgment sig n m} (d : Derivation (base (decls := decls) Ξ Φ) Γ j) :
    Derivation (base (decls := decls) Ξ Ψ) Γ j :=
  d.changeFaces i.wf fun _ k =>
    ⟨i.wf, i.useAt _ k (bySlot (T := theory) d.regular.ctx.wf k).proof.form⟩

end Faces

inductive Tree (n : Nat)
  | leaf (p : Point sig n)
  | test (x y : Point sig n) (l r : Tree n)

def Tree.run (f : Tm sig n m) : Tree n → Tm sig n m
  | .leaf p => .eval f p
  | .test x y l r => .glue (le x y) (le y x) (l.run f) (r.run f)

def Fits (Ξ : CubeCtx sig n) : Tree n → Prop
  | .leaf _ => True
  | .test x y l r => Typed Ξ x interval ∧ Typed Ξ y interval ∧ Fits Ξ l ∧ Fits Ξ r

inductive Reach (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) : Tree n → Point sig n → Type
  | leaf {p : Point sig n} : Reach Ξ Φ (.leaf p) p
  | left {l r : Tree n} {p x y : Point sig n} : D Ξ Φ (le x y) → Reach Ξ Φ l p → Reach Ξ Φ (.test x y l r) p
  | right {l r : Tree n} {p x y : Point sig n} : D Ξ Φ (le y x) → Reach Ξ Φ r p → Reach Ξ Φ (.test x y l r) p

variable {d l r : Tree n}

def Reach.map (i : Faces Ξ Φ Ψ) : {d : Tree n} → Reach Ξ Φ d p → Reach Ξ Ψ d p
  | _, .leaf => .leaf
  | _, .left h a => .left (h.bind i.useAt) (a.map i)
  | _, .right h a => .right (h.bind i.useAt) (a.map i)

/-- Every test tree covers. Check an equation on each leaf. -/
def localize {Φ : TopeCtx sig n} (d : Tree n) (h : Fits Ξ d) (ha : HasType (base (decls := decls) Ξ Φ) Γ a A)
    (hb : HasType (base (decls := decls) Ξ Φ) Γ b A)
    (proof : ∀ {Ψ p}, Faces Ξ Φ Ψ → Reach Ξ Ψ d p → TmEq (base (decls := decls) Ξ Ψ) Γ a b A) :
    TmEq (base (decls := decls) Ξ Φ) Γ a b A := by
  match d with
  | .leaf _ => exact proof (.id ha.regular.ctx.wf) .leaf
  | .test x y l r =>
    let w := ha.regular.ctx
    obtain ⟨hx, hy, hl, hr⟩ := h
    let f := leForm hx hy
    let g := leForm hy hx
    refine .localEq ⟨w.wf, leTotal hx hy⟩ ha hb ?_ ?_
    · apply localize l hl (ha.addHyp w f) (hb.addHyp w f)
      intro Ψ p j a
      exact proof j.drop (.left (j.useAt _ .here f) a)
    · apply localize r hr (ha.addHyp w g) (hb.addHyp w g)
      intro Ψ p j a
      exact proof j.drop (.right (j.useAt _ .here g) a)
termination_by structural d

/-- The computation rule is stable under any change of face assumptions. -/
structure Pasted (Ξ : CubeCtx sig n) (Φ : TopeCtx sig n) (Γ : Ctx sig n m)
    (f : Tm sig n m) (A : Ty sig n m) (d : Tree n) where
  typed : HasType (base (decls := decls) Ξ Φ) Γ (d.run f) A
  compute : ∀ {Ψ p}, Faces Ξ Φ Ψ → Reach Ξ Ψ d p →
    TmEq (base (decls := decls) Ξ Ψ) Γ (d.run f) (.eval f p) A

def pasting {Φ : TopeCtx sig n} (d : Tree n) (h : Fits Ξ d) (c : IsType (base (decls := decls) Ξ Φ) Γ A)
    (val : ∀ {Ψ p}, Faces Ξ Φ Ψ → Reach Ξ Ψ d p → HasType (base (decls := decls) Ξ Ψ) Γ (.eval f p) A)
    (agree : ∀ {Ψ p q}, Faces Ξ Φ Ψ → Reach Ξ Ψ d p → Reach Ξ Ψ d q →
      TmEq (base (decls := decls) Ξ Ψ) Γ (.eval f p) (.eval f q) A) :
    Pasted (decls := decls) Ξ Φ Γ f A d := by
  match d with
  | .leaf p =>
    exact ⟨val (.id c.regular.ctx.wf) .leaf, fun i a => by cases a; exact .refl (val i .leaf)⟩
  | .test x y l r =>
    obtain ⟨hx, hy, hl, hr⟩ := h
    let a := leForm hx hy
    let b := leForm hy hx
    let i := Faces.id (Ξ := Ξ) (Φ := Φ) c.regular.ctx.wf
    let L := pasting l hl ((i.add a).map c)
      (fun j e => val j.drop (.left (j.useAt _ .here a) e))
      (fun j e t => agree j.drop (.left (j.useAt _ .here a) e) (.left (j.useAt _ .here a) t))
    let R := pasting r hr ((i.add b).map c)
      (fun j e => val j.drop (.right (j.useAt _ .here b) e))
      (fun j e t => agree j.drop (.right (j.useAt _ .here b) e) (.right (j.useAt _ .here b) t))
    let O := i.add (.conj a b)
    let both : D Ξ ((Tope.conj (le x y) (le y x)) :: Φ) (.conj (le x y) (le y x)) := .hyp .here (.conj a b)
    have overlap : TmEq (base (decls := decls) Ξ ((Tope.conj (le x y) (le y x)) :: Φ)) Γ (l.run f) (r.run f) A := by
      apply localize l hl ((O.head both.left).map L.typed) ((O.head both.right).map R.typed)
      intro Ψ p j e
      apply localize r hr (j.map ((O.head both.left).map L.typed)) (j.map ((O.head both.right).map R.typed))
      intro Ω q k t
      let u := j.thenTo k
      let h := both.bind u.useAt
      let s := O.thenTo u
      exact .trans (L.compute (s.head h.left) (e.map k))
        (.trans (agree s (.left h.left (e.map k)) (.right h.right t))
          (.sym (R.compute (s.head h.right) t)))
    have branch {Ψ} (j : Faces Ξ Φ Ψ) :
        Branches (base (decls := decls) Ξ Ψ) Γ (le x y) (le y x) (l.run f) (r.run f) A :=
      ⟨⟨j.wf, leTotal hx hy⟩, j.map c, (j.lift a).map L.typed, (j.lift b).map R.typed,
        (j.lift (.conj a b)).map overlap⟩
    refine ⟨(branch i).paste, ?_⟩
    intro Ψ p j e
    cases e with
    | left k t => exact .trans ((branch j).betaL ⟨j.wf, k⟩) (L.compute (j.head k) t)
    | right k t => exact .trans ((branch j).betaR ⟨j.wf, k⟩) (R.compute (j.head k) t)
termination_by structural d

end RSTT.Simplicial.Segal.Split
