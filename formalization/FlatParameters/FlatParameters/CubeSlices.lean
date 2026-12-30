import FlatParameters.CubeLines

/-! A lift of a line is equivalent to pointwise lifts by the previously
derived comparison of section and postcomposition fibers. Here we work
in U₀, the universe of the interval. -/
namespace RSTT.FlatParameters.Detection
open TT Transpose
variable {Γ : Env} {a b f g e u t w : Expr}

def lifts (a f g : Expr) := Transpose.lifts I a f g
def compare (a b f g : Expr) := atParameters 0 I a b f g
def assemble (a b f g u : Expr) := Expr.two .app (.one .fst (compare a b f g)) u
def slice (a b f g u t : Expr) :=
  Expr.two .app (inverseTerm (.one .snd (compare a b f g)) u) t
def family (a b f : Expr) := Expr.bind .lam b (fiber (a.wk 0) (f.wk 0) (.var 0))
def uniqueAt (a b f g e : Expr) := Test.pull 0 0 (powerFiber a f g)
  (Equiv.symm 0 0 (lifts a f g) (powerFiber a f g) (compare a b f g))
  (Test.product 0 I (family a b f) g e)
def uniquePower (a b f e : Expr) :=
  Expr.bind .lam b.power (uniqueAt (a.wk 0) (b.wk 0) (f.wk 0) (.var 0) (e.wk 0))

theorem familyBeta (a b f t : Expr) : Conv (.two .app (family a b f) t) (fiber a f t) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _

theorem wk_family (a b f : Expr) :
    (family a b f).wk 0 = family (a.wk 0) (b.wk 0) (f.wk 0) := by
  rw [wk_subst (family _ _ _)]
  simp only [family,sub,sub_fiber,sub_wk]
  simp only [← wk_subst]; rfl

theorem atSlice (hu : Judges Γ u (lifts a f g)) (ht : Judges Γ t I) :
    Judges Γ (.two .app u t) (endAt a f g t) := by
  have k := hu.app ht
  rw [← sub_replace,sub_fiber] at k
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at k
  exact k

section
variable (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0)) (hf : Judges Γ f (a.fn b))
include ha hb hf

theorem liftsTyped (hg : Judges Γ g b.power) :
    Judges Γ (lifts a f g) (.univ 0) :=
  Transpose.liftsTyped (.basic .interval) ha hb hf hg

theorem compareTyped (hg : Judges Γ g b.power) :
    Judges Γ (compare a b f g) (equivType (lifts a f g) (powerFiber a f g)) :=
  atParametersTyped (.basic .interval) ha hb hf hg

theorem assembleTyped (hg : Judges Γ g b.power) (hu : Judges Γ u (lifts a f g)) :
    Judges Γ (assemble a b f g u) (powerFiber a f g) :=
  (Judges.fst (compareTyped ha hb hf hg)).applyFn hu

theorem sliceTyped (hg : Judges Γ g b.power) (hu : Judges Γ u (powerFiber a f g))
    (ht : Judges Γ t I) : Judges Γ (slice a b f g u t) (endAt a f g t) :=
  atSlice (inverseAt (equivProof (compareTyped ha hb hf hg)) hu) ht

theorem familyTyped : Judges Γ (family a b f) (b.fn (.univ 0)) :=
  .lam hb (fiberTyped (ha.wk b) (hb.wk b) (hf.wkFn b) .here)

theorem pointwise (he : Judges Γ e (embedding a b f)) :
    Judges Γ e (Test.pointwise b (family a b f)) := by
  refine he.conv (Test.pointwiseTyped hb (familyTyped ha hb hf)) (.bind (.refl _) (Test.propCongr ?_))
  rw [Display.eval,wk_family]
  exact (familyBeta _ _ _ _).symm

theorem uniqueAtTyped (hg : Judges Γ g b.power) (he : Judges Γ e (embedding a b f)) :
    Judges Γ (uniqueAt a b f g e) (Test.prop (powerFiber a f g)) := by
  have s := liftsTyped ha hb hf hg
  have r := powerFiberTyped ha hb hf hg
  have p := Test.productTyped (.basic .interval) (familyTyped ha hb hf) hg
    (pointwise ha hb hf he)
  refine Test.pullTyped r s (Equiv.symmTyped s r (compareTyped ha hb hf hg))
    (p.conv (Test.propTyped s) (Test.propCongr (.bind (.refl _) ?_)))
  rw [Display.sectionBody,wk_family]
  exact familyBeta _ _ _ _

theorem uniquePowerTyped (he : Judges Γ e (embedding a b f)) :
    Judges Γ (uniquePower a b f e) (embedding a.power b.power (powMap a f)) := by
  let w := b.power
  have h := Judges.here (Γ:=Γ) (a:=b.power)
  rw [wk_power] at h
  rw [embedding,wk_power,wk_powMap]
  exact .lam hb.power (uniqueAtTyped (ha.wk w) (hb.wk w) (hf.wkFn w) h (wkEmbedding he w))

end
end RSTT.FlatParameters.Detection
