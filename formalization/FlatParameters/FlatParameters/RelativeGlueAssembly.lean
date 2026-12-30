import FlatParameters.RelativeGluePoint

/-! The relative restriction problem over a section of the target
family is the restriction problem for the fibers of the family map.
Cut the fiber first, then apply the sum criterion to the target. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def arrow (b : Form) := arr b (U 0)
def condition (b w d : Form) := lam b fun i => arr (app w i) (app d i)
def glueAt (b f g h w : Form) := lam b fun i => glued (app f i) (app g i) (app h i) (app w i)
def inputs (b : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  bind (arrow b) fun f => bind (arrow b) fun g => bind (familyMap b f g) fun h =>
    bind (arrow b) (body f g h)

def assembleRule (b r : Form) := inputs b all fun f g h w =>
  arr (app r g) (arr (all (rows b g) fun s => app r (condition b w (over b f h s)))
    (app r (glueAt b f g h w)))
def fiberRule (b r : Form) := all (arrow b) fun f => all (arrow b) fun g =>
  all (familyMap b f g) fun h => arr (app r f) (arr (app r g)
    (all (rows b g) fun s => app r (over b f h s)))
def ortho (a b j : Form) := lam (arrow b) (orth a b j)
def atMaps (k : Form → Form → Form) :=
  all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j => k b (ortho a b j)

def sumRule (b r : Form) :=
  all (arrow b) fun t => all (all b fun i => arr (app t i) (U 0)) fun p =>
  arr (app r t) (arr (all (rows b t) fun f => app r (above b p f)) (app r (indexed b t p)))

def assembleTerm := lam (U 0) fun b => lam (arr (arrow b) (U 0)) fun r =>
  lam (sumRule b r) fun total =>
  inputs b lam fun f g h w =>
    lam (app r g) fun e =>
    lam (all (rows b g) fun s => app r (condition b w (over b f h s))) fun k =>
      let p := lam b fun i => lam (app g i) fun y =>
        arr (app w i) (Form.fiber (app f i) (app h i) y)
      four total g p e k

def assembleType := all (U 0) fun b => all (arr (arrow b) (U 0)) fun r =>
  arr (sumRule b r) (assembleRule b r)
theorem assembleChecked : Every .empty (assembleTerm 0) (assembleType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem sumMapBeta : Conv (relativeSum 0) (atMaps sumRule 0) := by
  iterate 5 apply Conv.bind (.refl _)
  exact .bind (.symm .beta) (.bind (.bind (.refl _) (.symm .beta)) (.symm .beta))

theorem fiberMapBeta : Conv (relativeFiber 0) (atMaps fiberRule 0) := by
  iterate 6 apply Conv.bind (.refl _)
  exact .bind (.symm .beta) (.bind (.symm .beta) (.bind (.refl _) (.symm .beta)))

theorem sumAtTyped (Γ : Env) : Judges Γ displayTotal (atMaps sumRule 0) :=
  (relativeSumTyped Γ).conv ((show Every .empty (atMaps sumRule 0) (.univ 1) from
    validate (by unfold accepts; decide +kernel)).closed 0 Γ) sumMapBeta

def useFibers (v : Expr) := evaluate (fiberBody 0) displayTotal v

theorem useFibersTyped {Γ : Env} {p : Expr} (hp : Judges Γ p (relativePaths 0)) :
    Judges Γ (useFibers p) (atMaps fiberRule 0) := by
  have h : Judges Γ (fiberBody 0) (fiberArgs 0) := fiberChecked.closed 0 Γ
  exact ((h.app (relativeSumTyped Γ)).app hp).conv
    ((show Every .empty (atMaps fiberRule 0) (.univ 1) from
      validate (by unfold accepts; decide +kernel)).closed 0 Γ) fiberMapBeta

end RSTT.FlatParameters.Derivation.RelativeGluing
