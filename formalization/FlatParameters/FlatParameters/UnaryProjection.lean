import FlatParameters.UnaryDetect
import FlatParameters.GluingDenseInner
import FlatParameters.LocalityProp

/-! A single comparison display encodes uniform locality of the
unary inequalities. The target and its locality witness vary
with the cube. The display has mere fibers in U₀ and base in U₁. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.Unary
open TT TT.Form TT.Induction Disjunction Horn LocalCut
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

def datum (a m : Form) := Form.sum (U 0) (simple a m)
def site (a m : Form) := Form.prod (arr a a) (Form.prod a (datum a m))
def input (a m f j d h : Form) := pair (site a m) f
  (pair (Form.prod a (datum a m)) j (pair (datum a m) d h))

def constraints (e m z : Form) :=
  let f := fst z
  let j := fst (snd z)
  twoBounds m j (app f j) (app f e)
def valid (a e m : Form) :=
  lam (site a m) fun z => TT.localAt (constraints e m z) (fst (snd (snd z)))

def params (bind : Disjunction.Binder) (r : Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun e => bind (op a) (r a e)

def uniqueType := all (U 0) fun w => all (U 0) fun d => mere (TT.localAt w d)
def uniqueRule := params all fun a e m => predProp (site a m) (valid a e m)
def uniqueTerm := lam uniqueType fun u => params lam fun a e m =>
  lam (site a m) fun z => two u (constraints e m z) (fst (snd (snd z)))
def unpackRule := params all fun a e m =>
  arr (all (site a m) (app (valid a e m))) (endpoints a e m)
def unpackTerm := params lam fun a e m =>
  lam (all (site a m) (app (valid a e m))) fun s =>
  lam (arr a a) fun f => lam a fun j => lam (U 0) fun d =>
  lam (simple a m d) fun h => app s (input a m f j d h)

def base := site I meet 0
def law := valid I hi meet 0

theorem baseTyped (Γ : Env) : Judges Γ base (.univ 1) :=
  closed (TT.checked 140 (by decide +kernel)) Γ

theorem lawTyped (Γ : Env) : Judges Γ law (base.fn (.univ 0)) :=
  closed (TT.checked 140 (by decide +kernel)) Γ

theorem uniqueChecked : Every .empty (uniqueTerm 0) (arr uniqueType uniqueRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem unpackChecked : Every .empty (unpackTerm 0) (unpackRule 0) :=
  validate (by unfold accepts; decide +kernel)

def specializeAt (s : Expr) := Expr.two .app (evaluate s (I 0) (hi 0)) (meet 0)
def witness := specializeAt (.two .app (uniqueTerm 0) Selection.fixedProof.read)
def unpack := specializeAt (unpackTerm 0)

theorem witnessTyped (Γ : Env) : Judges Γ witness (Test.pointwise base law) := by
  have x : Judges Γ (.two .app (uniqueTerm 0) Selection.fixedProof.read) (uniqueRule 0) :=
    (uniqueChecked.app Selection.fixedTyped).closed 0 Γ
  exact ((x.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)

theorem unpackTyped (Γ : Env) : Judges Γ unpack ((Ext.pi base law).fn (localUnary 0)) := by
  have x : Judges Γ (unpackTerm 0) (unpackRule 0) := unpackChecked.closed 0 Γ
  exact ((x.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)

def total := Display.total base law
def π₁ := Display.fst base law
def embedding := Detection.projectionEmbedding 1 0 base law witness
def lift (n : Nat) := Detection.face n total π₁
def fresh (Γ : Env) (n : Nat) := Detection.fresh Γ n base

theorem totalTyped (Γ : Env) : Judges Γ total (.univ 1) :=
  Display.totalTyped (baseTyped Γ) (lawTyped Γ)

theorem projectionTyped (Γ : Env) : Judges Γ π₁ (total.fn base) :=
  Display.fstTyped (baseTyped Γ) (lawTyped Γ)

theorem embeddingTyped (Γ : Env) : Judges Γ embedding (Detection.embedding total base π₁) :=
  Detection.projectionEmbeddingTyped (baseTyped Γ) (lawTyped Γ) (witnessTyped Γ)

theorem liftTyped (Γ : Env) (n : Nat) : Judges (fresh Γ n) (lift n) (.univ 1) :=
  Detection.fiberAtTop (Transpose.cubesTyped n (totalTyped _))
    (Transpose.cubesTyped n (baseTyped _)) (Transpose.actTyped n (totalTyped _) (projectionTyped _))

variable {Γ : Env} {z s p : Expr}
theorem testTyped (n : Nat) (hz : Judges (fresh Γ n) z (lift n)) :
    Judges Γ (Detection.liftingTest n total base π₁ embedding z)
      (Detection.projectionTest n base law) :=
  Detection.liftingTestTyped n (totalTyped _) (baseTyped _) (projectionTyped _) (embeddingTyped _) hz

def covers (Γ : Env) := ∀ n, ∃ z, Judges (fresh Γ n) z (lift n)

theorem reduction {R : Env → Expr → Prop} (sep : Detection.SeparatesAt 1 R)
    (h : covers Γ) : R Γ (Detection.complete base law) :=
  Detection.detectLarge sep (totalTyped _) (baseTyped _) (projectionTyped _) (embeddingTyped _) h

def useSection (s : Expr) := Expr.two .app unpack (Detection.read 0 base law s)
theorem useSectionTyped (hs : Judges Γ s (Detection.complete base law)) :
    Judges Γ (useSection s) (localUnary 0) :=
  (unpackTyped Γ).applyFn (Detection.readTyped (baseTyped Γ) (lawTyped Γ) hs)

/-- The comparison display is the only invocation of separation
needed here. The lifting hypotheses are stated on a fresh flat
cube in every dimension, including zero. -/
theorem gluing (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ t, Judges Δ t a))
    (h : covers Γ) (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) := by
  obtain ⟨s, hs⟩ := reduction (R := fun Δ a => ∃ t, Judges Δ t a) sep h
  exact ⟨_, Directed.localPointInner hp (useSectionTyped hs)⟩

end RSTT.FlatParameters.Derivation.GluingHorn.Unary
