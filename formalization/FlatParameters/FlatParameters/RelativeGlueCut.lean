import FlatParameters.RelativeGlueAssembly

/-! A common test proves the pointwise property of the fibers and
the stability of the directed glue under the relative cut. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 23000
set_option maxHeartbeats 4600000

def stable (s : Form) := all (U 0) fun f => all (U 0) fun g => all (arr f g) fun h =>
  arr (app s f) (arr (app s g) (all g fun y => app s (Form.fiber f h y)))
def simpleStable := all (U 0) fun a => all (GluingHorn.op a) fun m =>
  stable (lam (U 0) (GluingHorn.simple a m))
def simpleBody := lam localFiber fun fib => lam (U 0) fun a => lam (GluingHorn.op a) fun m =>
  lam (U 0) fun f => lam (U 0) fun g => lam (arr f g) fun h =>
  lam (GluingHorn.simple a m f) fun u => lam (GluingHorn.simple a m g) fun v => lam g fun y =>
  lam a fun i => lam a fun j =>
    let w := either (ord m i j) (ord m j i)
    app (six fib w f g h (two u i j) (two v i j)) y

theorem stableChecked : Every .empty (simpleBody 0) (arr localFiber simpleStable 0) :=
  validate (by unfold accepts; decide +kernel)

def simpleOp := evaluate (.two .app (simpleBody 0) atFiber) (I 0) (GluingHorn.meet 0)
theorem simpleTyped (Γ : Env) : Judges Γ simpleOp (stable GluingHorn.simpleCode 0) := by
  have w : Judges Γ (simpleBody 0) (arr localFiber simpleStable 0) := stableChecked.closed 0 Γ
  exact ((w.app (atFiberTyped Γ)).app (.basic .interval)).app (.basic .meet)

def atEach (b s f : Form) := all b fun i => app s (app f i)
def labels (a t b l r s p : Form) := all (arrow t) fun f => all (arrow t) fun g =>
  all (familyMap t f g) fun h => all (GluingHorn.op a) fun k =>
    arr (atEach t s f) (arr (atEach t s g) (arr (app p f) (arr (app p g)
      (app p (glueAt t f g h (GluingHorn.indexing t b l r k))))))

def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun t => bind a fun b =>
  bind (arr t a) fun l => bind (arr t a) fun r => bind (arr (U 0) (U 0)) fun s =>
  bind (arr (arrow t) (U 0)) (body a t b l r s)

def specification := params all fun a t b l r s p =>
  arr (assembleRule t p) (arr (fiberRule t p) (arr (stable s)
    (arr (GluingHorn.cutTest a t b l r s p) (labels a t b l r s p))))

def assemble := params lam fun a t b l r s p =>
  lam (assembleRule t p) fun total => lam (fiberRule t p) fun across =>
  lam (stable s) fun loc => lam (GluingHorn.cutTest a t b l r s p) fun cut =>
  lam (arrow t) fun f => lam (arrow t) fun g =>
  lam (familyMap t f g) fun h => lam (GluingHorn.op a) fun k =>
  lam (atEach t s f) fun u => lam (atEach t s g) fun v =>
  lam (app p f) fun e => lam (app p g) fun d =>
    let w := GluingHorn.indexing t b l r k
    let onFiber := six across f g h e d
    let extend := lam (rows t g) fun y =>
      let sim := lam t fun i =>
        six loc (app f i) (app g i) (app h i) (app u i) (app v i) (app y i)
      four cut k (over t f h y) sim (onFiber y)
    six total f g h w d extend

theorem cutChecked : Every .empty (assemble 0) (specification 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.RelativeGluing
