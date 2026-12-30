import SimplicialSound.Coordinates

/-!
# A term-indexed interpretation of fixed-boundary abstraction

A program reads an extension variable, evaluates its body at a tree of
points and abstracts over a new shape. The same tree runs on the
boundary. Coding includes no operator for a simplex or for a retract.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

open Diagrams

variable {C : Shape I} {F : Shape J} {d : Tree 1}
  {src : Shape.Inclusion theory F L} {dst : Shape.Inclusion theory C K}

def body (d : Tree 1) (f : Tm sig n m) : Tm sig (n+1) m :=
  (change (fun _ => .var 0) d).run (f.ps .weaken)

def lambda (K : Shape I) (d : Tree 1) : Tm sig n m :=
  .lam (.extLam K (body d (.var 0)))

theorem body_ps {a : Nat} (d : Tree 1) (f : Tm sig n m) (σ : PSub sig n a) :
    (body d f).ps σ.lift = body d (f.ps σ) := by
  rw [body,body,run_ps,change_comp,Tm.weak_lift]
  rfl

theorem body_sub {a : Nat} (d : Tree 1) (f : Tm sig n m) (τ : TSub sig n m a) :
    (body d f).sub (τ.ps .weaken) = body d (f.sub τ) := by
  rw [body,body,run_sub,Tm.mixed]

theorem lambda_ps {a : Nat} (K : Shape I) (d : Tree 1) (σ : PSub sig n a) :
    (lambda (m := m) K d).ps σ = lambda K d := by
  rw [lambda,Tm.ps,Tm.ps,body_ps]
  rfl

theorem lambda_sub {a : Nat} (K : Shape I) (d : Tree 1) (τ : TSub sig n m a) :
    (lambda K d).sub τ = lambda K d := by
  rw [lambda,Tm.sub,Tm.sub,body_sub]
  rfl

/-- The singleton point context can be recovered after weakening. -/
theorem body_inj {d e : Tree 1} (f : Tm sig n m) (h : body d f = body e f) : d = e := by
  have runInj {a b : Nat} (f : Tm sig a b) (q r : Tree a) (h : q.run f = r.run f) :
      q = r := by
    induction q generalizing r with
    | leaf p =>
      cases r with
      | leaf p' => exact congrArg Tree.leaf (Tm.eval.inj h).2
      | test => exact nomatch h
    | test x y l s il ir =>
      cases r with
      | leaf => exact nomatch h
      | test x' y' l' r' =>
        obtain ⟨t,_,e₁,e₂⟩ := Tm.glue.inj h
        have hx := (Tope.rel.inj t).2.1
        have hy := (Tope.rel.inj t).2.2
        rw [hx,hy,il _ e₁,ir _ e₂]
  have t := congrArg (change (fun _ => Point.var (n := 1) 0))
    (runInj _ _ _ h)
  have u : (PSub.comp (fun _ : Fin 1 => Point.var (S := sig) (n := n+1) 0)
      (fun _ => Point.var (n := 1) 0)) = Point.var := by
    funext j
    have a : j = 0 := Subsingleton.elim _ _
    rw [a]
    rfl
  rw [change_comp, change_comp, u, change_id, change_id] at t
  exact t

/-- Compute the body by the evaluator for generic active leaves and then
interpret abstraction by the internal power adjunction. -/
def pre (c : Plan K L d) (f : Hom W (Double.power (geo L) X)) :
    Hom W (Double.power (geo K) X) :=
  curry (action c ((fresh K).comp (snd W _)) (f.comp (fst _ _)))

theorem pre_map (c : Plan K L d) (f : Hom W (Double.power (geo L) X)) :
    pre c f = (restrict (Plan.map c) X).comp f := by
  change curry ((uncurry f).comp (tensor (.id _) (Plan.map c))) = _
  rw [curry_restrict,curry_uncurry]

theorem pre_beta (c : Plan K L d) (f : Hom W (Double.power (geo L) X)) (p : Hom W (geo K)) :
    (uncurry (pre c f)).comp (pair (.id _) p) = action c ((fresh K).comp p) f := by
  rw [pre,uncurry_curry]
  rfl

theorem pre_natural (c : Plan K L d) (f : Hom W (Double.power (geo L) X)) (g : Hom V W) :
    pre c (f.comp g) = (pre c f).comp g := by
  rw [pre_map,pre_map]
  rfl

/-- The syntax of the term determines the tree. The two plans provide
its typing and coherence data on the ambient and boundary shapes. -/
structure Program {I J : Cube sig} {C K : Shape I} {F L : Shape J}
    (src : Shape.Inclusion theory F L) (dst : Shape.Inclusion theory C K)
    (f : Tm sig n m) where
  tree : Tree 1
  full : Plan K L tree
  rim : Plan C F tree
  raw : f = lambda K tree

namespace Program
variable (c : Program src dst f)
  {b : Hom W (Double.power (geo F) X)} {a : Hom W (Double.power (geo C) X)}

theorem sameTree (e : Program src dst f) : c.tree = e.tree :=
  body_inj (.var (n := n) (m := m+1) 0)
    (Tm.extLam.inj (Tm.lam.inj (c.raw.symm.trans e.raw))).2.2

/-- Guard evaluation and shape restriction commute on the nose. -/
theorem boundary (t : Fill (embed src) b) :
    (restrict (embed dst) X).comp (pre c.full t.map) = pre c.rim b := by
  rw [pre_map, pre_map]
  refine Eq.trans ?_ (congrArg (restrict (Plan.map c.rim) X).comp (asLift t).lies)
  apply Hom.ext
  intro i j x
  apply Hom.ext
  intro u v y
  exact congrArg (t.map.app x).app (Prod.ext rfl (Hom.at (Plan.square c.full c.rim dst src) y.2))

/-- The specified boundary may be presented in a different but equal
form. In particular the diagonal of the composite has the old boundary. -/
def applyTo (e : pre c.rim b = a) (t : Fill (embed src) b) : Fill (embed dst) a :=
  asFill ⟨pre c.full t.map,(c.boundary t).trans e⟩

theorem apply_map (e : pre c.rim b = a) (t : Fill (embed src) b) :
    (c.applyTo e t).map = (restrict (Plan.map c.full) X).comp t.map :=
  pre_map _ _

theorem natural (e : pre c.rim b = a) (t : Fill (embed src) b) (g : Hom V W) :
    c.applyTo ((pre_natural c.rim b g).trans (congrArg (fun h => Hom.comp h g) e))
        (Diagrams.pull t g) = Diagrams.pull (c.applyTo e t) g :=
  Sec.ext (pre_natural c.full _ _)

theorem independent (c' : Program src dst f)
    (e : pre c.rim b = a) (e' : pre c'.rim b = a) (t : Fill (embed src) b) :
    c.applyTo e t = c'.applyTo e' t := by
  apply Sec.ext
  rw [apply_map,apply_map]
  have z : Plan.map c.full = Plan.map c'.full := by
    have h := c.sameTree c'
    cases c
    cases c'
    cases h
    exact Hom.ext fun _ => Subtype.ext rfl
  rw [z]

theorem eval (e : pre c.rim b = a) (t : Fill (embed src) b) (p : Hom W (geo K)) :
    (Extension.eval (c.applyTo e t) p).map = action c.full ((fresh K).comp p) t.map :=
  pre_beta _ _ _

theorem eta (e : pre c.rim b = a) (t : Fill (embed src) b) :
    Extension.abstractBody (Extension.openBody (c.applyTo e t)) = c.applyTo e t :=
  Extension.eta _

end Program

end RSTT.Simplicial.Families.Sound
