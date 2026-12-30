import FlatParameters.MarkedReplacement

/-! Compare absolute and relative matching conditions. A witness on
the total family of the fibers gives orthogonality of each marked
fiber above a marked section of the base. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows indexed above familyMap over)
open MarkDistribution (mark under fibers)
set_option maxRecDepth 35000
set_option maxHeartbeats 8600000

def matched (t w g y : Form) := lam t fun j => mark (app w j) (app g j) (app y j)
def data (_t w f g h y j : Form) := under (app w j) (app g j)
  (fibers (app f j) (app g j) (app h j)) (app y j)
def layer (t w f g h y u : Form) := lam t fun j =>
  lam (mark (app w j) (app g j) (app y j)) fun m =>
    data t w f g h y j (app u j) (fst m) (snd m)
def source (t u : Form) := lam t fun i => fst (app u i)
def alongFiber (t f h y : Form) := all t fun i => Form.fiber (app f i) (app h i) (app y i)

def diagram (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun t => k (predicate t) fun r =>
  k (arrow t) fun w => k (arrow t) fun f => k (arrow t) fun g =>
  k (familyMap t f g) fun h => k (rows t g) (body t r w f g h)
def verticalRule (t r w f g h y : Form) :=
  let base := matched t w g y
  all (alongFiber t f h y) fun u =>
    arr (app r base) (arr (app r (matched t w f (source t u)))
      (all (rows t base) fun m => app r (above t (layer t w f g h y u) m)))
def columnRule := diagram all fun t r w f g h y =>
  arr (vertical t r) (verticalRule t r w f g h y)

def columnBody := lam move fun shift => lam MarkDistribution.fiberRule fun same =>
  diagram lam fun t r w f g h y =>
    let base := matched t w g y
    lam (vertical t r) fun vert => lam (alongFiber t f h y) fun u =>
    lam (app r base) fun a => lam (app r (matched t w f (source t u))) fun b =>
      let d := matched t w f (source t u)
      let p := layer t w f g h y u
      let e := indexed t base p
      let cmp := lam t fun j =>
        six same (app w j) (app f j) (app g j) (app h j) (app y j) (app u j)
      four vert base p a (six shift t r d e cmp b)

def columnArgs := arr move (arr MarkDistribution.fiberRule columnRule)
theorem columnChecked : Every .empty (columnBody 0) (columnArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def columnOp := evaluate (columnBody 0) moveOp MarkDistribution.fiberOp
theorem columnTyped (Γ : Env) : Judges Γ columnOp (columnRule 0) := by
  have h : Judges Γ (columnBody 0) (columnArgs 0) := columnChecked.closed 0 Γ
  exact (h.app (moveTyped Γ)).app (MarkDistribution.fiberTyped Γ)

end RSTT.FlatParameters.Derivation.MarkedRows
