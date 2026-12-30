import FlatParameters.UnaryPower

/-! Assemble a lift of a small line in a large codomain from ordinary
pointwise lifts. The path is constructed by extending to a large test
and restricting the function equality there. -/
namespace RSTT.FlatParameters.Derivation.SmallPower
open TT Script
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

def mixedRule := piT (U 0) fun x => piT (U 1) fun b =>
  piT (arr x b) fun f => piT (arr x b) fun g => arr (hom x f g) (path f g)

def mixedTerm := lam (extType 1) fun ext => lam (U 0) fun x => lam (U 1) fun b =>
  lam (arr x b) fun f => lam (arr x b) fun g => lam (hom x f g) fun h =>
    let extend := up x b
    let cut := down x b
    let d := arr x b
    let vf := app cut (app extend f)
    let vg := app cut (app extend g)
    let p := apply5 ext (thick x) (lam (thick x) fun _ => b) (app extend f) (app extend g)
      (lam (thick x) fun z => app h (fst z))
    let q := joinPath 1 d vf vg g (ap cut p) (eta g)
    joinPath 1 d f vf g (reversePath 1 d vf f (eta f)) q

def assembleRule := piT (U 0) fun x => piT (U 1) fun a => piT (U 1) fun b =>
  piT (arr a b) fun f => piT (arr x b) fun g =>
    arr (sections x a f g) (fiberT (arr x a) (post x a f) g)

def assembleTerm := lam mixedRule fun ext =>
  lam (U 0) fun x => lam (U 1) fun a => lam (U 1) fun b =>
  lam (arr a b) fun f => lam (arr x b) fun g => lam (sections x a f g) fun h =>
    let r := lam x fun z => fst (app h z)
    let p := apply5 ext x b (app (post x a f) r) g (lam x fun z => snd (app h z))
    pair (fiberT (arr x a) (post x a f) g) r p

theorem mixedChecked : Every .empty mixedTerm.read (arr (extType 1) mixedRule).read :=
  verified (t := mixedTerm) (a := arr (extType 1) mixedRule) 100
    (by unfold derivable; decide +kernel)
theorem assembleChecked : Every .empty assembleTerm.read (arr mixedRule assembleRule).read :=
  verified (t := assembleTerm) (a := arr mixedRule assembleRule) 100
    (by unfold derivable; decide +kernel)

def assembly := Expr.two .app assembleTerm.read (byExt mixedTerm.read)

theorem assemblyTyped (Γ : Env) : Judges Γ assembly assembleRule.read := by
  have m : Judges Γ mixedTerm.read ((extType 1).read.fn mixedRule.read) := mixedChecked.closed 0 Γ
  have a : Judges Γ assembleTerm.read (mixedRule.read.fn assembleRule.read) :=
    assembleChecked.closed 0 Γ
  exact a.applyFn (m.applyFn (functionExtensionality Γ 1))

end RSTT.FlatParameters.Derivation.SmallPower

namespace RSTT.FlatParameters.Detection.Assembly
open TT Transpose
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
variable {Γ : Env} {a b f q u : Expr}

def input (a f q : Expr) := (lifts a f q).fn (powerFiber a f q)
def data (a b f : Expr) := Expr.bind .pi b.power (input (a.wk 0) (f.wk 0) (.var 0))
def arrows (a b : Expr) := Expr.bind .pi (a.fn b) (data (a.wk 0) (b.wk 0) (.var 0))
def source (a : Expr) := Expr.bind .pi (.univ 1) (arrows (a.wk 0) (.var 0))
theorem sub_input (s : Sub) (a f q : Expr) :
    sub s (input a f q) = input (sub s a) (sub s f) (sub s q) := by
  simp only [input,lifts,sub_lifts,sub_powerFiber,sub_fn,I,sub]
theorem sub_data (s : Sub) (a b f : Expr) :
    sub s (data a b f) = data (sub s a) (sub s b) (sub s f) := by
  simp only [data,sub,Expr.power,sub_fn,sub_input,sub_wk]; rfl
theorem sub_arrows (s : Sub) (a b : Expr) :
    sub s (arrows a b) = arrows (sub s a) (sub s b) := by
  simp only [arrows,sub,sub_fn,sub_data,sub_wk]; rfl
theorem sub_source (s : Sub) (a : Expr) :
    sub s (source a) = source (sub s a) := by
  simp only [source,sub,sub_arrows,sub_wk]; rfl

def join (a b f q u : Expr) :=
  Expr.two .app (evaluate (evaluate (.two .app Derivation.SmallPower.assembly I) a b) f q)
    (.bind .lam I u)

theorem joinTyped (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) (hq : Judges Γ q b.power)
    (hu : Judges (Γ.bind I) u (fiber (a.wk 0) (f.wk 0) (Display.eval q))) :
    Judges Γ (join a b f q u) (powerFiber a f q) := by
  have t : Judges Γ (.two .app Derivation.SmallPower.assembly I)
      (.bind .pi (.univ 1) (source (.var 0))) :=
    (Derivation.SmallPower.assemblyTyped Γ).app (.basic .interval)
  have t1 := t.app ha
  rw [← sub_replace,sub_source] at t1
  change Judges Γ _ (source a) at t1
  have t2 := t1.app hb
  rw [← sub_replace,sub_arrows,sub_replace,Expr.sub_wk] at t2
  change Judges Γ _ (arrows a b) at t2
  have t3 := t2.app hf
  rw [← sub_replace,sub_data,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at t3
  change Judges Γ _ (data a b f) at t3
  have t4 := t3.app hq
  rw [← sub_replace,sub_input,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at t4
  exact t4.applyFn (.lam (.basic .interval) hu)

end RSTT.FlatParameters.Detection.Assembly
