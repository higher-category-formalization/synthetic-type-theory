import SimplicialSound.Coordinates

/-!
# The six-leaf comparison formula at every stage

The proof reads interval inequalities out of a reachable leaf. The
maxima and minima occur only on the semantic finite chains.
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
  {u : Point sig n} {a b : Fin (i+2)}

open Interpretation

theorem maxValue (a₀ : (chain i).Assigns Ξ ρ) (a₁ : (chain i).Satisfies ρ Φ)
    (e : High Ξ Φ p q u) (x : (chain i).eval ρ p = .atom a)
    (y : (chain i).eval ρ q = .atom b) :
    (chain i).eval ρ u = .atom ((if a.val ≤ b.val then b else a) : Fin (i+2)) := by
  cases e with
  | original d =>
    have z := (chain_models i).sound d a₀ a₁
    rw [le,Interpretation.test,x,y] at z
    have h : b.val ≤ a.val := z
    rw [x]
    apply congrArg Val.atom
    split
    · exact Fin.ext (Nat.le_antisymm ‹a.val ≤ b.val› h)
    · rfl
  | other d =>
    have z := (chain_models i).sound d a₀ a₁
    rw [le,Interpretation.test,x,y] at z
    have h : a.val ≤ b.val := z
    rw [y, ite_eq_left h]

theorem minValue (a₀ : (chain i).Assigns Ξ ρ) (a₁ : (chain i).Satisfies ρ Φ)
    (e : Low Ξ Φ p q u) (x : (chain i).eval ρ p = .atom a)
    (y : (chain i).eval ρ q = .atom b) :
    (chain i).eval ρ u = .atom ((if a.val ≤ b.val then a else b) : Fin (i+2)) := by
  cases e with
  | original d =>
    have z := (chain_models i).sound d a₀ a₁
    rw [le,Interpretation.test,x,y] at z
    have h : a.val ≤ b.val := z
    rw [x, ite_eq_left h]
  | other d =>
    have z := (chain_models i).sound d a₀ a₁
    rw [le,Interpretation.test,x,y] at z
    have h : b.val ≤ a.val := z
    rw [y]
    apply congrArg Val.atom
    split
    · exact Fin.ext (Nat.le_antisymm h ‹a.val ≤ b.val›)
    · rfl

def middleAt (k : Split.Side) (y s t : Fin (i+2)) : Fin (i+2) :=
  match k with | .omit1 => (if y.val ≤ t.val then y else t) | .omit2 => (if y.val ≤ s.val then s else y)

theorem outputValue {a b c d e : Point sig n} (a₀ : (chain i).Assigns Ξ ρ)
    (a₁ : (chain i).Satisfies ρ Φ) (v : Output Ξ Φ a b c d e k u)
    {x y z s t : Fin (i+2)}
    (hx : (chain i).eval ρ a = .atom x) (hy : (chain i).eval ρ b = .atom y)
    (hz : (chain i).eval ρ c = .atom z) (hs : (chain i).eval ρ d = .atom s)
    (ht : (chain i).eval ρ e = .atom t) :
    (chain i).eval ρ u = .pair (.pair (.atom ((if x.val ≤ s.val then s else x) : Fin (i+2)))
      (.atom (middleAt k y s t))) (.atom ((if z.val ≤ t.val then z else t) : Fin (i+2))) := by
  cases v with
  | one p q r =>
    simp only [middleAt,PrismRetract.triple,Interpretation.eval,maxValue a₀ a₁ p hx hs,minValue a₀ a₁ q hy ht,
      minValue a₀ a₁ r hz ht]
  | two p q r =>
    simp only [middleAt,PrismRetract.triple,Interpretation.eval,maxValue a₀ a₁ p hx hs,maxValue a₀ a₁ q hy hs,
      minValue a₀ a₁ r hz ht]

theorem cut_spec {m n : Nat} (k : Split.Side) (q : (geo Split.box).level m n)
    {x y z s t : Fin (m+2)}
    (h : q.val = .pair (.pair (.pair (.atom x) (.atom y)) (.atom z)) (.pair (.atom s) (.atom t))) :
    ((cut k).app q).val = .pair (.pair (.atom ((if x.val ≤ s.val then s else x) : Fin (m+2)))
      (.atom (match k with
        | .omit1 => ((if y.val ≤ t.val then y else t) : Fin (m+2))
        | .omit2 => ((if y.val ≤ s.val then s else y) : Fin (m+2)))))
      (.atom ((if z.val ≤ t.val then z else t) : Fin (m+2))) := by
  let d := (fresh Split.box).app q
  let c := fullPlan k
  have v := chosen d.property.1 c.fits
  obtain ⟨Ψ,w,⟨f,u⟩⟩ := v.locate c.fits c.wf d.property.2
  let o := result (argument Split.box).proof f u
  change (chain m).eval d.val (choose d.val (sixTree k)) = _
  refine outputValue d.property.1 w o (x := x) (y := y) (z := z) (s := s) (t := t) ?_ ?_ ?_ ?_ ?_
  · exact congrArg (fun t => t.fst.fst.fst) h
  · exact congrArg (fun t => t.fst.fst.snd) h
  · exact congrArg (fun t => t.fst.snd) h
  · exact congrArg (fun t => t.snd.fst) h
  · exact congrArg (fun t => t.snd.snd) h

theorem diagonal_spec {m n : Nat} (k : Split.Side) (q : (geo (simplex 3)).level m n)
    {x y z : Fin (m+2)}
    (h : q.val = .pair (.pair (.atom x) (.atom y)) (.atom z)) :
    ((diagonal k).app q).val = .pair q.val
      (match k with | .omit1 => .pair (.atom x) (.atom y) | .omit2 => .pair (.atom y) (.atom z)) := by
  cases k
  · exact congrArg (fun t => Val.pair q.val t.fst) h
  · exact congrArg (fun t => Val.pair q.val (.pair t.fst.snd t.snd)) h

end RSTT.Simplicial.Families.Sound
