import FlatParameters.RelativeGlueTotal
import FlatParameters.RelativeGlueLocal

/-! The restriction criterion for dependent sums with varying
base, expressed on the families themselves. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

def rows (b f : Form) := all b (app f)
def slice (a j f : Form) := lam a fun i => app f (app j i)
def orth (a b j f : Form) := isEquiv (rows b f) (rows a (slice a j f))
  (lam (rows b f) (slice a j))
def above (b p f : Form) := lam b fun i => two p i (app f i)
def indexed (b t p : Form) := lam b fun i => Form.sum (app t i) (app (app p i))

def relativeSum := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arr b (U 0)) fun t => all (all b fun i => arr (app t i) (U 0)) fun p =>
  arr (orth a b j t)
    (arr (all (rows b t) fun f => orth a b j (above b p f)) (orth a b j (indexed b t p)))

theorem sumSort : Every .empty (relativeSum 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem sumBeta : Conv (displaySumType 0).read (relativeSum 0) := by
  iterate 6 apply Conv.bind (.refl _)
  apply Conv.bind
  · apply Conv.bind (.refl _)
    refine Limits.byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.symm .beta)
    · exact .bind (.refl _) (.trans (.two .beta .beta)
        (.symm (.trans .beta .beta)))
  · refine Limits.byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.symm .beta)
    · exact .bind (.refl _) (.trans (.bind .beta (.two .beta (.refl _)))
        (.symm (.trans .beta .beta)))

theorem relativeSumTyped (Γ : Env) : Judges Γ displayTotal (relativeSum 0) :=
  (displayTotalTyped Γ).conv (sumSort.closed 0 Γ) sumBeta

def relativePaths := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arr b (U 0)) fun t => arr (orth a b j t)
    (all (rows b t) fun f => all (rows b t) fun g =>
      orth a b j (lam b fun i => eq (app f i) (app g i)))

def familyMap (b f g : Form) := all b fun i => arr (app f i) (app g i)
def over (b f h s : Form) := lam b fun i => Form.fiber (app f i) (app h i) (app s i)
def relativeFiber := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arr b (U 0)) fun f => all (arr b (U 0)) fun g => all (familyMap b f g) fun h =>
  arr (orth a b j f) (arr (orth a b j g) (all (rows b g) fun s => orth a b j (over b f h s)))

def fiberBody := lam relativeSum fun total => lam relativePaths fun paths =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
  lam (arr b (U 0)) fun f => lam (arr b (U 0)) fun g => lam (familyMap b f g) fun h =>
  lam (orth a b j f) fun e => lam (orth a b j g) fun d => lam (rows b g) fun s =>
    let p := lam b fun i => lam (app f i) fun x => eq (two h i x) (app s i)
    let k := lam (rows b f) fun w =>
      two (five paths a b j g d) (lam b fun i => two h i (app w i)) s
    app (six total a b j f p e) k

def fiberArgs := arr relativeSum (arr relativePaths relativeFiber)
theorem fiberChecked : Every .empty (fiberBody 0) (fiberArgs 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.RelativeGluing
