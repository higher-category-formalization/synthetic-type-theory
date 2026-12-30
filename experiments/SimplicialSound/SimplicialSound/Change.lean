import SimplicialSound.Active

/-!
# Substituting into a guarded evaluation

Point substitution acts on every test and every leaf. Ordinary
substitution acts on the argument diagram, including any surrounding
binders in it. Both commute literally with producing the raw term.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

variable {a b : Nat} {d : Tree n} {U : Base theory a} {σ : PSub sig n a}

def change (σ : PSub sig n a) : Tree n → Tree a
  | .leaf p => .leaf (p.subst σ)
  | .test x y l r => .test (x.subst σ) (y.subst σ) (change σ l) (change σ r)

theorem change_id (d : Tree n) : change Point.var d = d := by
  induction d <;> simp only [change, Point.subst_id, *]

theorem change_comp (d : Tree n) (σ : PSub sig n a) (τ : PSub sig a b) :
    change τ (change σ d) = change (σ.comp τ) d := by
  induction d <;> simp only [change, Point.subst_comp, *]

theorem run_ps (d : Tree n) (f : Tm sig n m) (σ : PSub sig n a) :
    (d.run f).ps σ = (change σ d).run (f.ps σ) := by
  induction d <;> simp only [change, Tree.run, Tm.ps, le, Tope.subst, *]

theorem run_sub (d : Tree n) (f : Tm sig n m) (τ : TSub sig n m a) :
    (d.run f).sub τ = d.run (f.sub τ) := by
  induction d <;> simp only [Tree.run, Tm.sub, *]

theorem choose_change (d : Tree n) (σ : PSub sig n a) (ρ : (chain i).Env a) :
    choose ρ (change σ d) = (choose ((chain i).pull ρ σ) d).subst σ := by
  induction d with
  | leaf => rfl
  | test x y l r hl hr =>
    have e : (chain i).test ρ (le (x.subst σ) (y.subst σ)) ↔
        (chain i).test ((chain i).pull ρ σ) (le x y) :=
      (chain i).test_subst _ _ (le x y)
    rw [change,choose,choose]
    split
    · rename_i h
      rw [ite_eq_left (e.mp h),hl]
    · rename_i h
      rw [ite_eq_right (mt e.mpr h),hr]

theorem value_change (d : Tree n) (σ : PSub sig n a) (ρ : (chain i).Env a) :
    (chain i).eval ρ (choose ρ (change σ d)) =
      (chain i).eval ((chain i).pull ρ σ) (choose ((chain i).pull ρ σ) d) := by
  rw [choose_change, Interpretation.eval_subst]

/-- The proof only uses the old and new charts to know that the
chosen values lie in their domain. It is independent of their proofs. -/
theorem Chart.natural (c : Chart B K d) (e : BaseMap B U σ) (g : Chart U K (change σ d)) :
    g.map = c.map.comp (substitute e) :=
  Hom.ext fun z => Subtype.ext (value_change d σ z.val)

def action (c : Chart B K d) (w : Hom W (points B)) (u : Hom W (Double.power (geo K) X)) :
    Hom W X :=
  (uncurry u).comp (pair (.id _) (c.map.comp w))

theorem action_pull (c : Chart B K d) (w : Hom W (points B)) (u : Hom W (Double.power (geo K) X))
    (e : Hom V W) : action c (w.comp e) (u.comp e) = (action c w u).comp e := rfl

theorem action_ps (c : Chart B K d) (e : BaseMap B U σ) (g : Chart U K (change σ d))
    (w : Hom W (points U)) (u : Hom W (Double.power (geo K) X)) :
    action g w u = action c ((substitute e).comp w) u := by
  rw [action, c.natural e g]
  rfl

theorem action_leaf (c : Chart B K d) (w : Hom W (points B)) (u : Hom W (Double.power (geo K) X))
    (hp : Typed B.cube p I) (b : Holds B (K.atPoint p))
    (e : Reach B.cube B.faces d p) :
    action c w u = (uncurry u).comp (pair (.id _) ((coordinates hp b).comp w)) := by
  have z : c.map = coordinates hp b :=
    Hom.ext fun x => Subtype.ext (c.compute x (active_of_reach x.property.1 x.property.2 e))
  rw [action,z]

end RSTT.Simplicial.Families.Sound
