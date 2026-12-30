import Foundation.RSTT.Ordinary.Derived.Diagram
import Foundation.RSTT.Simplicial.Prism
import Foundation.RSTT.Shape.Transport

/-!
# RS v5, Proposition 3.7

A section on the prism clamps the third coordinate to the interval
between the second and first. These are branches of a term. No
minimum or maximum is added to the point language.
-/
namespace RSTT.Simplicial.PrismRetract

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {f : Tm sig n m} {x y z : Point sig n}

abbrev prism := (simplex 2).product (simplex 1)

def triple (x y z : Point sig n) : Point sig n := .pair (.pair x y) z

/-- The point equations for explicit triples are independent of all faces. -/
structure Coordinates {n : Nat} (B : Base (Language.mk theory decls) n) (x y z : Point sig n) where
  first : Deriv theory B.cube B.faces (.eq (triple x y z).fst.fst x)
  second : Deriv theory B.cube B.faces (.eq (triple x y z).fst.snd y)
  third : Deriv theory B.cube B.faces (.eq (triple x y z).snd z)

def coordinates (hx : Typed B.cube x interval) (hy : Typed B.cube y interval)
    (hz : Typed B.cube z interval) : Coordinates B x y z :=
  let a := Typed.pair hx hy
  let h := (Typed.pair a hz).fst
  ⟨.trans (.fstCongr h (.betaFst a hz)) (.betaFst hx hy),
   .trans (.sndCongr h (.betaFst a hz)) (.betaSnd hx hy), .betaSnd a hz⟩

def member (w : WF B.cube B.faces) (zy : Deriv theory B.cube B.faces (le z y))
    (yx : Deriv theory B.cube B.faces (le y x)) :
    Holds B ((simplex 3).atPoint (triple x y z)) :=
  let e := coordinates (B := B) (leSides yx.form).2 (leSides yx.form).1 (leSides zy.form).1
  ⟨w, .conj (.relCongr (S := sig) () e.third.symm e.second.symm zy)
    (.relCongr (S := sig) () e.second.symm e.first.symm yx)⟩

def value (u : HasType B Γ f (.diagram (simplex 3) A))
    (zy : Deriv theory B.cube B.faces (le z y)) (yx : Deriv theory B.cube B.faces (le y x)) :
    HasType B Γ (.eval f (triple x y z)) A :=
  Diagram.eval u (.pair (.pair (leSides yx.form).2 (leSides yx.form).1) (leSides zy.form).1)
    (member u.regular.ctx.wf zy yx)

/-- Both overlaps change only the middle entry. -/
def middleEq {y' : Point sig n} (u : HasType B Γ f (.diagram (simplex 3) A))
    (zy : Deriv theory B.cube B.faces (le z y)) (yx : Deriv theory B.cube B.faces (le y x))
    (e : Deriv theory B.cube B.faces (.eq y y')) :
    TmEq B Γ (.eval f (triple x y z)) (.eval f (triple x y' z)) A :=
  let hx := (leSides yx.form).2
  let hy := (leSides yx.form).1
  let hz := (leSides zy.form).1
  let p := member (B := B) u.regular.ctx.wf zy yx
  let h := Typed.pair (Typed.pair hx hy) hz
  let r := Deriv.pairCongr (.pair hx hy) hz (.pairCongr hx hy (.refl hx) e) (.refl hz)
  Diagram.evalEq u h (r.rightTyped h) p
    ⟨p.context, (simplex 3).transport h r p.proof⟩ ⟨p.context, r⟩

def upper (f : Tm sig n m) (x y z : Point sig n) : Tm sig n m :=
  .glue (le z x) (le x z) (.eval f (triple x z y)) (.eval f (triple x x y))

def paste (f : Tm sig n m) (x y z : Point sig n) : Tm sig n m :=
  .glue (le z y) (le y z) (.eval f (triple x y y)) (upper f x y z)

def inner (u : HasType B Γ f (.diagram (simplex 3) A))
    (yx : Deriv theory B.cube B.faces (le y x)) (yz : Deriv theory B.cube B.faces (le y z)) :
    Branches B Γ (le z x) (le x z) (.eval f (triple x z y)) (.eval f (triple x x y)) A := by
  let hx := (leSides yx.form).2
  let hz := (leSides yz.form).2
  let w := u.regular.ctx
  let p := leForm hz hx
  let q := leForm hx hz
  let a := value u yx (leRefl hx)
  refine ⟨⟨w.wf, leTotal hz hx⟩, a.regular.out, ?_, a.addHyp w q, ?_⟩
  · exact value (u.addHyp w p) (yz.weaken _) (.hyp .here p)
  · let h := (bySlot (T := theory) (w.wf.cons (.conj p q)) .here).proof
    exact middleEq (u.addHyp w (.conj p q)) (yz.weaken _) h.left (leAntisymm h.left h.right)

def outer (u : HasType B Γ f (.diagram (simplex 3) A))
    (yx : Deriv theory B.cube B.faces (le y x)) (hz : Typed B.cube z interval) :
    Branches B Γ (le z y) (le y z) (.eval f (triple x y y)) (upper f x y z) A := by
  let hy := (leSides yx.form).1
  let w := u.regular.ctx
  let p := leForm hz hy
  let q := leForm hy hz
  let a := value u (leRefl hy) yx
  refine ⟨⟨w.wf, leTotal hz hy⟩, a.regular.out, a.addHyp w p, ?_, ?_⟩
  · exact (inner (u.addHyp w q) (yx.weaken _) (.hyp .here q)).paste
  · let v := u.addHyp w (.conj p q)
    let h := (bySlot (T := theory) (w.wf.cons (.conj p q)) .here).proof
    let k := (inner v (yx.weaken _) h.right).betaL
      ⟨v.regular.ctx.wf, leTrans h.left (yx.weaken _)⟩
    exact .trans (middleEq v (leRefl hy) (yx.weaken _) (leAntisymm h.right h.left)) (.sym k)

variable {p : Point sig n}

/-- The two comparisons taken by the middle branch, with both
equalities allowed. -/
def middle (u : HasType B Γ f (.diagram (simplex 3) A))
    (yz : Deriv theory B.cube B.faces (le y z))
    (zx : Deriv theory B.cube B.faces (le z x)) :
    TmEq B Γ (paste f x y z) (.eval f (triple x z y)) A :=
  let yx := leTrans yz zx
  let w := u.regular.ctx.wf
  .trans ((outer u yx (leSides yz.form).2).betaR ⟨w, yz⟩)
    ((inner u yx yz).betaL ⟨w, zx⟩)

def shuffle (p : Point sig n) : Point sig n := triple p.fst.fst p.snd p.fst.snd

theorem shuffleTyped (hp : Typed B.cube p (power 3)) : Typed B.cube (shuffle p) (power 3) :=
  .pair (.pair hp.fst.fst hp.snd) hp.fst.snd

/-- The shuffle followed by itself is the identity by product βη.
Its equality proof uses no face assumptions. -/
def shuffleTwice {Ξ : CubeCtx sig n} {Φ : TopeCtx sig n} (hp : Typed Ξ p (power 3)) :
    Deriv theory Ξ Φ (.eq (shuffle (shuffle p)) p) :=
  let e := coordinates (B := (⟨Ξ, Φ⟩ : Base theory n)) hp.fst.fst hp.snd hp.fst.snd
  let h := Typed.pair (Typed.pair hp.fst.fst hp.snd) hp.fst.snd
  .trans (.pairCongr (.pair h.fst.fst h.snd) h.fst.snd
    (.trans (.pairCongr h.fst.fst h.snd e.first e.third) (.symm (.eta hp.fst))) e.second)
    (.symm (.eta hp))

def shuffleMiddle (hp : Typed B.cube p (power 3))
    (h : Holds B ((simplex 3).atPoint p)) :
    let q := shuffle p
    Deriv theory B.cube B.faces (le q.fst.snd q.snd) ×
    Deriv theory B.cube B.faces (le q.snd q.fst.fst) :=
  let e := coordinates (B := B) hp.fst.fst hp.snd hp.fst.snd
  ⟨.relCongr (S := sig) () e.second.symm e.third.symm h.proof.left,
   .relCongr (S := sig) () e.third.symm e.first.symm h.proof.right⟩

def shuffleMember (hp : Typed B.cube p (power 3))
    (h : Holds B ((simplex 3).atPoint p)) : Holds B (prism.atPoint (shuffle p)) :=
  let a := shuffleMiddle hp h
  ⟨h.context, .conj (leTrans a.1 a.2) .truth⟩

def atPoint (f : Tm sig n m) (p : Point sig n) : Tm sig n m :=
  paste f p.fst.fst p.fst.snd p.snd

def extend (f : Tm sig n m) : Tm sig n m :=
  .extLam prism (atPoint (f.ps .weaken) (.var 0))

def restrict (f : Tm sig n m) : Tm sig n m :=
  .extLam (simplex 3) (.eval (f.ps .weaken) (shuffle (.var 0)))

def body (u : HasType B Γ f (.diagram (simplex 3) A)) :
    HasType (B.over prism) (Γ.ps .weaken) (atPoint (f.ps .weaken) (.var 0)) (A.ps .weaken) :=
  let h := genericMember (B := B) u.regular.ctx.wf prism
  (outer (Diagram.enter u prism) h.proof.left (.snd (.var 0))).paste

def extendTyped (u : HasType B Γ f (.diagram (simplex 3) A)) :
    HasType B Γ (extend f) (.diagram prism A) :=
  .shapeLam u.regular.ctx (body u)

def restrictBody (u : HasType B Γ f (.diagram prism A)) :
    HasType (B.over (simplex 3)) (Γ.ps .weaken) (.eval (f.ps .weaken) (shuffle (.var 0)))
      (A.ps .weaken) :=
  let h := genericMember (B := B) u.regular.ctx.wf (simplex 3)
  Diagram.eval (Diagram.enter u (simplex 3)) (shuffleTyped (B := B.over (simplex 3)) (.var 0))
    (shuffleMember (.var 0) h)

def restrictTyped (u : HasType B Γ f (.diagram prism A)) :
    HasType B Γ (restrict f) (.diagram (simplex 3) A) :=
  .shapeLam u.regular.ctx (restrictBody u)

private theorem open_single (g : Tm sig n m) (p : Point sig n) :
    g.openSection.ps (.single p) = .eval g p := by
  simp only [Tm.openSection, Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id]
  rfl

def evaluate (u : HasType B Γ f (.diagram (simplex 3) A)) (hp : Typed B.cube p (power 3))
    (h : Holds B (prism.atPoint p)) : TmEq B Γ (.eval (extend f) p) (atPoint f p) A := by
  have e := (Diagram.openBeta u.regular.ctx (body u)).atMember hp h
  simp only [Judgment.ps, open_single, Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at e
  simp only [atPoint, paste, upper, Tm.ps, Tm.ps_comp, PSub.weaken_single, Tm.ps_id,
    triple, Tope.subst, le, Point.subst, PSub.single_zero] at e
  exact e

/-- On the middle simplex the two β steps select the double shuffle.
Only the remaining point equation uses product computation. -/
def evaluateShuffle (u : HasType B Γ f (.diagram (simplex 3) A))
    (hp : Typed B.cube p (power 3)) (h : Holds B ((simplex 3).atPoint p)) :
    TmEq B Γ (.eval (extend f) (shuffle p)) (.eval f p) A :=
  let w := shuffleMiddle hp h
  let eq := shuffleTwice (Φ := B.faces) hp
  let t := shuffleTyped (B := B) hp
  .trans (evaluate u t (shuffleMember hp h)) (.trans (middle u w.1 w.2)
    (Diagram.evalEq u (shuffleTyped (B := B) t) hp (member h.context w.1 w.2) h ⟨h.context, eq⟩))

theorem extend_ps {k : Nat} (f : Tm sig n m) (σ : PSub sig n k) :
    (extend f).ps σ = extend (f.ps σ) := by
  simp only [extend, atPoint, paste, upper, Tm.ps, Tm.weak_lift, triple, Tope.subst, le,
    Point.subst, PSub.lift_zero]

def restrictExtend (u : HasType B Γ f (.diagram (simplex 3) A)) :
    TmEq B Γ (restrict (extend f)) f (.diagram (simplex 3) A) := by
  let w := u.regular.ctx
  have e := Diagram.openBeta w (restrictBody (extendTyped u))
  have d := evaluateShuffle (Diagram.enter u (simplex 3)) (.var 0) (genericMember w.wf (simplex 3))
  rw [← extend_ps] at d
  exact Diagram.eqOfOpen (restrictTyped (extendTyped u)) u (.trans e d)

theorem restrict_sub {k : Nat} (f : Tm sig n m) (σ : TSub sig n m k) :
    (restrict f).sub σ = restrict (f.sub σ) := by
  simp only [restrict, Tm.sub, Tm.mixed]

/-- The internal retraction of RS 3.7 along the middle simplex. -/
def retract (c : IsType B Γ A) :
    JudgmentalRetract B Γ (.diagram (simplex 3) A) (.diagram prism A)
      (.lam (extend (.var 0))) (.lam (restrict (.var 0))) := by
  let l := Derivation.snoc c.regular.ctx (Diagram.form (simplex 3) c)
  let r := Derivation.snoc c.regular.ctx (Diagram.form prism c)
  have u : HasType B _ (.var 0) ((Ty.diagram (simplex 3) A).sub TSub.shift) := .var l 0
  have v : HasType B _ (.var 0) ((Ty.diagram prism A).sub TSub.shift) := .var r 0
  rw [Ty.diagram_sub] at u v
  refine .ofBodies ?_ ?_ ?_
  · rw [Ty.diagram_sub]
    exact extendTyped u
  · rw [Ty.diagram_sub]
    exact restrictTyped v
  · rw [restrict_sub, Ty.diagram_sub]
    exact restrictExtend u

end RSTT.Simplicial.PrismRetract
