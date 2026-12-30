import FlatParameters.RelativeGlueConclusion

/-! Specialize the closed syntax to actual families, including open
families. The comparison map has no separate lift-preservation field. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT
set_option maxRecDepth 26000
set_option maxHeartbeats 3900000

def Map (x f g : Expr) := Expr.bind .pi x ((Display.eval f).fn (Display.eval g))
def Product (x : Expr) := Products.pairOf x (.basic .interval)
def atFirst (f : Expr) := Expr.two .app (f.wk 0) (.one .fst (.var 0))
def eqZero := Expr.two .ident (.one .snd (.var 0)) (.basic .lo)
def Glue (x f g h : Expr) := Expr.bind .lam (Product x)
  (.bind .sigma (atFirst g) ((eqZero.wk 0).fn
    (fiber ((atFirst f).wk 0) ((atFirst h).wk 0) (.var 0))))
def Tests (x f : Expr) :=
  Products.pairOf (Categories.pointSimp x f)
    (Products.pairOf (Categories.pointRezk x f) (Triangle.inner x f))

def output (x f g h : Expr) :=
  (Tests x f).fn ((Tests x g).fn (Tests (Product x) (Glue x f g h)))
def third (x f g : Expr) :=
  Expr.bind .pi (Map x f g) (output (x.wk 0) (f.wk 0) (g.wk 0) (.var 0))
def second (x f : Expr) :=
  Expr.bind .pi (x.fn (.univ 0)) (third (x.wk 0) (f.wk 0) (.var 0))
def first (x : Expr) :=
  Expr.bind .pi (x.fn (.univ 0)) (second (x.wk 0) (.var 0))

theorem sub_Map (s : Sub) (x f g : Expr) :
    sub s (Map x f g) = Map (sub s x) (sub s f) (sub s g) := by
  simp only [Map,sub,sub_fn,Display.eval,sub_wk]; rfl
theorem sub_Product (s : Sub) (x : Expr) : sub s (Product x) = Product (sub s x) := by
  simp only [Product,Products.sub_pairOf,sub]
theorem sub_Glue (s : Sub) (x f g h : Expr) :
    sub s (Glue x f g h) = Glue (sub s x) (sub s f) (sub s g) (sub s h) := by
  simp only [Glue,sub,sub_Product,sub_fn,sub_fiber,sub_wk,eqZero,atFirst]; rfl
theorem sub_Tests (s : Sub) (x f : Expr) :
    sub s (Tests x f) = Tests (sub s x) (sub s f) := by
  simp only [Tests,Products.sub_pairOf,Categories.pointSimp,Categories.pointRezk,
    Display.sub_sections,Triangle.inner,Triangle.sub_allTriangles,
    constSub s (Categories.simplicialTyped .empty), constSub s (Categories.rezkTyped .empty),
    constSub s (Triangle.hornTestTyped .empty)]
theorem sub_output (s : Sub) (x f g h : Expr) :
    sub s (output x f g h) = output (sub s x) (sub s f) (sub s g) (sub s h) := by
  simp only [output,sub_fn,sub_Tests,sub_Product,sub_Glue]
theorem sub_third (s : Sub) (x f g : Expr) :
    sub s (third x f g) = third (sub s x) (sub s f) (sub s g) := by
  simp only [third,sub,sub_Map,sub_output,sub_wk]; rfl
theorem sub_second (s : Sub) (x f : Expr) :
    sub s (second x f) = second (sub s x) (sub s f) := by
  simp only [second,sub,sub_fn,sub_third,sub_wk]; rfl
theorem sub_first (s : Sub) (x : Expr) :
    sub s (first x) = first (sub s x) := by
  simp only [first,sub,sub_fn,sub_second,sub_wk]; rfl

theorem applyTo {Γ : Env} {n : Nat} {k x f g h u v : Expr} (hk : Judges Γ k (lemma27 n 0))
    (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Tests x f)) (hv : Judges Γ v (Tests x g)) :
    ∃ z, Judges Γ z (Tests (Product x) (Glue x f g h)) := by
  have a : Judges Γ k (.bind .pi (.univ n) (first (.var 0))) := hk
  have b := a.app hx
  rw [← sub_replace,sub_first] at b
  change Judges Γ _ (first x) at b
  have c := b.app hf
  rw [← sub_replace,sub_second,sub_replace,Expr.sub_wk] at c
  change Judges Γ _ (second x f) at c
  have d := c.app hg
  rw [← sub_replace,sub_third,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at d
  change Judges Γ _ (third x f g) at d
  have e := d.app hh
  rw [← sub_replace,sub_output] at e
  simp only [sub_replace,Expr.sub_wk] at e
  exact ⟨_, (e.applyFn hu).applyFn hv⟩

end RSTT.FlatParameters.Derivation.RelativeGluing
