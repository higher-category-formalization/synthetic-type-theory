import SimplicialModels
import Foundation.RSTT.Simplicial.Segal.Split.Inner

/-!
# Arbitrary comparison trees on the face context

The finite-chain evaluator uses one branch on a tie. The certificate
assigns the same geometric point to every active leaf. A restriction
can turn a strict inequality into a tie, so the second fact is essential
to naturality.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

variable {ρ : (chain i).Env n} {Ξ : CubeCtx sig n} {Φ : TopeCtx sig n}
  {d : Tree n}

/-- An active leaf need not be the one selected by the evaluator. -/
inductive Active (ρ : (chain i).Env n) : Tree n → Point sig n → Prop
  | leaf {p : Point sig n} : Active ρ (.leaf p) p
  | left {x y p : Point sig n} {l r : Tree n} :
      (chain i).test ρ (le x y) → Active ρ l p → Active ρ (.test x y l r) p
  | right {x y p : Point sig n} {l r : Tree n} :
      (chain i).test ρ (le y x) → Active ρ r p → Active ρ (.test x y l r) p

@[instance_reducible] def decideLe (ρ : (chain i).Env n) (x y : Point sig n) :
    Decidable ((chain i).test ρ (le x y)) := by
  rw [le, Interpretation.test]
  generalize (chain i).eval ρ x = a
  generalize (chain i).eval ρ y = b
  cases a <;> cases b <;> first | exact isFalse id | exact Fin.decLe _ _

attribute [local instance] decideLe

def choose (ρ : (chain i).Env n) : Tree n → Point sig n
  | .leaf p => p
  | .test x y l r => if (chain i).test ρ (le x y) then choose ρ l else choose ρ r

theorem chosen (a : (chain i).Assigns Ξ ρ) (e : Fits Ξ d) :
    Active ρ d (choose ρ d) := by
  induction d with
  | leaf => exact .leaf
  | test x y l r left right =>
    obtain ⟨hx,hy,hl,hr⟩ := e
    rw [choose]
    split
    · exact .left ‹_› (left hl)
    · have c : (chain i).test ρ (le x y) ∨ (chain i).test ρ (le y x) :=
        (chain_models i).sound (Φ := []) (leTotal hx hy) a (fun _ h => nomatch h)
      exact .right (c.resolve_left ‹_›) (right hr)

theorem Active.shift (f : Arrow j i) (h : Active ρ d p) :
    Active (fun s => Transfer.shift f (ρ s)) d p := by
  induction h with
  | leaf => exact .leaf
  | left e _ h => exact .left (shift_test f _ _ e) h
  | right e _ h => exact .right (shift_test f _ _ e) h

theorem active_of_reach (a : (chain i).Assigns Ξ ρ) (s : (chain i).Satisfies ρ Φ)
    (h : Reach Ξ Φ d p) : Active ρ d p := by
  induction h with
  | leaf => exact .leaf
  | left e _ h => exact .left ((chain_models i).sound e a s) h
  | right e _ h => exact .right ((chain_models i).sound e a s) h

/-- Realize a semantic branch in a syntactic face extension by adding
exactly the guards of that branch. No reflection of entailment. -/
theorem Active.locate (a : Active ρ d p) (f : Fits Ξ d)
    (w : WF Ξ Φ) (s : (chain i).Satisfies ρ Φ) :
    ∃ Ψ, (chain i).Satisfies ρ Ψ ∧ Nonempty (Faces Ξ Φ Ψ × Reach Ξ Ψ d p) := by
  induction a generalizing Φ with
  | leaf => exact ⟨Φ,s,⟨.id w,.leaf⟩⟩
  | left h _ ih =>
    obtain ⟨hx,hy,hl,_⟩ := f
    let g := leForm hx hy
    obtain ⟨Ψ,b,⟨z,v⟩⟩ := ih hl (w.cons g) (s.cons h)
    exact ⟨Ψ,b,⟨z.drop,.left (z.useAt _ .here g) v⟩⟩
  | right h _ ih =>
    obtain ⟨hx,hy,_,hr⟩ := f
    let g := leForm hy hx
    obtain ⟨Ψ,b,⟨z,v⟩⟩ := ih hr (w.cons g) (s.cons h)
    exact ⟨Ψ,b,⟨z.drop,.right (z.useAt _ .here g) v⟩⟩

/-- Syntactic obligations for acting on a fixed diagram. Membership
and agreement are checked in each local face context. -/
structure Chart (B : Base theory n) (K : Shape I) (d : Tree n) where
  wf : WF B.cube B.faces
  fits : Fits B.cube d
  typed : ∀ {Ψ p}, Faces B.cube B.faces Ψ → Reach B.cube Ψ d p → Typed B.cube p I
  land : ∀ {Ψ p}, Faces B.cube B.faces Ψ → Reach B.cube Ψ d p →
    D B.cube Ψ (K.atPoint p)
  agree : ∀ {Ψ p q}, Faces B.cube B.faces Ψ → Reach B.cube Ψ d p →
    Reach B.cube Ψ d q → D B.cube Ψ (.eq p q)

namespace Chart

variable (c : Chart B K d)

include c in
theorem inside (a : (chain i).Assigns B.cube ρ) (s : (chain i).Satisfies ρ B.faces)
    (v : Active ρ d p) : (chain i).Contains K ((chain i).eval ρ p) := by
  obtain ⟨Ψ,b,⟨z,u⟩⟩ := v.locate c.fits c.wf s
  exact (a.atPoint (c.typed z u) K).mp ((chain_models i).sound (c.land z u) a b)

include c in
theorem equal (a : (chain i).Assigns B.cube ρ) (s : (chain i).Satisfies ρ B.faces)
    (v : Active ρ d p) (t : Active ρ d q) :
    (chain i).eval ρ p = (chain i).eval ρ q := by
  obtain ⟨Ψ,b,⟨z,u⟩⟩ := v.locate c.fits c.wf s
  obtain ⟨Ω,g,⟨y,j⟩⟩ := t.locate c.fits z.wf b
  exact (chain_models i).sound (c.agree (z.thenTo y) (u.map y) j) a g

def map : Hom (points B) (geo K) where
  app {m _} z :=
    ⟨(chain m).eval z.val (choose z.val d),
      c.inside z.property.1 z.property.2 (chosen z.property.1 c.fits)⟩
  nat f g z := by
    let t := (points B).pull f g z
    exact Subtype.ext ((c.equal t.property.1 t.property.2 (chosen t.property.1 c.fits)
      ((chosen z.property.1 c.fits).shift f)).trans (shift_eval f z.val _).symm)

theorem compute (z : (points B).level i j) (h : Active z.val d p) :
    (c.map.app z).val = (chain i).eval z.val p :=
  c.equal z.property.1 z.property.2 (chosen z.property.1 c.fits) h

/-- This is also ordinary RSTT typing of the very same pasted term,
including its calculus-C point comparisons and all local β rules. -/
def typedTerm {F : Shape I} (v : IsType B Γ A)
    (u : HasType B Γ f (.ext F K (A.ps .weaken) t)) :
    Pasted B.cube B.faces Γ f A d :=
  pasting _ c.fits v
    (fun j e => Split.eval (j.map u) (c.typed j e) ⟨j.wf,c.land j e⟩)
    (fun j e a => Split.compare (j.map u) (c.typed j e) (c.typed j a)
      ⟨j.wf,c.land j e⟩ ⟨j.wf,c.land j a⟩ (c.agree j e a))

end Chart

end RSTT.Simplicial.Families.Sound
