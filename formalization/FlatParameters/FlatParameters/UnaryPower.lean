import FlatParameters.CubeReduction
import FlatParameters.QinvRule

/-! Powering an embedding in U₁ by a U₀ type. Use a contractible
extra coordinate to move the exponent to U₁. No cumulativity
or mixed-universe function extensionality rule is assumed. -/

namespace RSTT.FlatParameters.Derivation.SmallPower
open TT Script
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def call (f a b : Script) := app (app f a) b
def run (f a b c : Script) := app (call f a b) c
def apply5 (f a b c d e : Script) := call (run f a b c) d e
def unique (a : Script) := piT a fun x => piT a (path x)
def mono (a b f : Script) := piT b fun y => unique (fiberT a f y)
def comp (a f g : Script) := lam a fun x => app f (app g x)
def preRule := piT (U 1) fun a => piT (U 1) fun b => piT (U 1) fun z =>
  piT (equiv a z) fun e => piT (arr z b) fun f =>
    arr (mono z b f) (mono a b (comp a f (fst e)))
def reflectRule := piT (U 1) fun a => piT (U 1) fun b => piT (U 1) fun z =>
  piT (equiv b z) fun e => piT (arr a b) fun f =>
    arr (mono a z (comp a (fst e) f)) (mono a b f)
def viaEta (a b f h : Script) (forward : Bool) :=
  let d := arr a b
  let g := lam a fun x => app f x
  let m := lam d fun t => lam (path g t) fun _ => mono a b t
  if forward then elim 1 d g m h f (eta f)
  else elim 1 d f (lam d fun t => lam (path f t) fun _ => mono a b t)
    h g (reversePath 1 d g f (eta f))

def preTerm := lam (indEquivType 1) fun ind =>
  lam (U 1) fun a => lam (U 1) fun b =>
    let c := lam (U 1) fun z => lam (arr a z) fun k =>
      piT (arr z b) fun f => arr (mono z b f) (mono a b (comp a f k))
    run ind a c (lam (arr a b) fun f => lam (mono a b f) fun h => viaEta a b f h false)

def reflectTerm := lam (indEquivType 1) fun ind =>
  lam (U 1) fun a => lam (U 1) fun b =>
    let c := lam (U 1) fun z => lam (arr b z) fun k =>
      piT (arr a b) fun f => arr (mono a z (comp a k f)) (mono a b f)
    run ind b c (lam (arr a b) fun f => lam (mono a b (comp a (idF b) f)) fun h =>
      viaEta a b f h true)

def thick (x : Script) := sig x fun _ => point (U 0) x
def up (x a : Script) := lam (arr x a) fun f => lam (thick x) fun t => app f (fst t)
def down (x a : Script) := lam (arr (thick x) a) fun f =>
  lam x fun t => app f (pair (thick x) t (root (U 0) x))
def restores (x : Script) := lam (thick x) fun z =>
  let aux := point (U 0) x
  let mk := fun t u => pair (thick x) t u
  split z (lam (thick x) fun t => path (mk (fst t) (root (U 0) x)) t)
    (lam x fun t => lam aux fun u =>
      split u (lam aux fun w => path (mk t (root (U 0) x)) (mk t w))
        (lam (U 0) fun y => lam (path x y) fun p =>
          elim 1 (U 0) x (lam (U 0) fun b => lam (path x b) fun r =>
            path (mk t (root (U 0) x)) (mk t (pair aux b r)))
            (refl (mk t (root (U 0) x))) y p))

def largeRule := piT (U 0) fun x => piT (U 1) fun a =>
  eqv (arr x a) (arr (thick x) a) (up x a)
def largeTerm := lam (qinvType 1) fun inv => lam (extType 1) fun ext =>
  lam (U 0) fun x => lam (U 1) fun a =>
    let d := arr x a
    let r := arr (thick x) a
    let l := lam d eta
    let u := lam r fun f =>
      apply5 ext (thick x) (lam (thick x) fun _ => a)
        (app (up x a) (app (down x a) f)) f
        (lam (thick x) fun z => ap f (asT (app (restores x) z) (path (pair (thick x) (fst z) (root (U 0) x)) z)))
    app (apply5 inv d r (up x a) (down x a) l) u

def hereRule := piT (U 1) fun a => piT (U 1) fun b => piT (equiv a b) fun _ =>
  arr (unique a) (unique b)
def hereTerm := lam (indEquivType 1) fun ind => lam (U 1) fun a =>
  run ind a (lam (U 1) fun b => lam (arr a b) fun _ => arr (unique a) (unique b))
    (idF (unique a))
def standard := piT (U 1) fun x => piT (U 1) fun a => piT (U 1) fun b =>
  piT (arr a b) fun f => arr (mono a b f) (mono (arr x a) (arr x b) (post x a f))
def standardTerm := lam (sectionType 1) fun sec => lam (extType 1) fun ext =>
  lam hereRule fun send =>
  lam (U 1) fun x => lam (U 1) fun a => lam (U 1) fun b =>
  lam (arr a b) fun f => lam (mono a b f) fun h => lam (arr x b) fun g =>
    let l := sections x a f g
    let r := fiberT (arr x a) (post x a f) g
    let p := lam l fun u => lam l fun v =>
      apply5 ext x (lam x fun t => fiberT a f (app g t)) u v
        (lam x fun t => run h (app g t) (app u t) (app v t))
    app (run send l r (apply5 sec x a b f g)) p

def rule := piT (U 0) fun x => piT (U 1) fun a => piT (U 1) fun b =>
  piT (arr a b) fun f => arr (mono a b f) (mono (arr x a) (arr x b) (post x a f))
def term := lam preRule fun pre => lam reflectRule fun back =>
  lam largeRule fun widen => lam standard fun full =>
  lam (U 0) fun x => lam (U 1) fun a => lam (U 1) fun b =>
  lam (arr a b) fun f => lam (mono a b f) fun h =>
    let e := fun t => pair (equiv (arr x t) (arr (thick x) t)) (up x t) (call widen x t)
    let l := apply5 full (thick x) a b f h
    let r := app (apply5 pre (arr x a) (arr (thick x) b) (arr (thick x) a)
      (e a) (post (thick x) a f)) l
    app (apply5 back (arr x a) (arr x b) (arr (thick x) b) (e b) (post x a f)) r

def preInputs := arr (indEquivType 1) preRule
def reflectInputs := arr (indEquivType 1) reflectRule
def hereInputs := arr (indEquivType 1) hereRule
def largeInputs := arr (qinvType 1) (arr (extType 1) largeRule)
def standardInputs := arr (sectionType 1) (arr (extType 1) (arr hereRule standard))
def inputs := arr preRule (arr reflectRule (arr largeRule (arr standard rule)))

theorem preChecked : Every .empty preTerm.read preInputs.read :=
  verified (t := preTerm) (a := preInputs) 100 (by unfold derivable; decide +kernel)

theorem reflectChecked : Every .empty reflectTerm.read reflectInputs.read :=
  verified (t := reflectTerm) (a := reflectInputs) 100 (by unfold derivable; decide +kernel)

theorem hereChecked : Every .empty hereTerm.read hereInputs.read :=
  verified (t := hereTerm) (a := hereInputs) 100 (by unfold derivable; decide +kernel)

theorem largeChecked : Every .empty largeTerm.read largeInputs.read :=
  verified (t := largeTerm) (a := largeInputs) 100 (by unfold derivable; decide +kernel)

theorem standardChecked : Every .empty standardTerm.read standardInputs.read :=
  verified (t := standardTerm) (a := standardInputs) 100 (by unfold derivable; decide +kernel)

theorem termChecked : Every .empty term.read inputs.read :=
  verified (t := term) (a := inputs) 100 (by unfold derivable; decide +kernel)

def byInd (t : Expr) := Expr.two .app t (shift 1 (indEquiv 0).read)
def byExt (t : Expr) := Expr.two .app t (shift 1 extProof.read)
def large := byExt (.two .app largeTerm.read (qinvRule 1).read)
def ordinary := Expr.two .app (byExt (.two .app standardTerm.read (sectionProof 1)))
  (byInd hereTerm.read)
def proof := evaluate (evaluate term.read (byInd preTerm.read) (byInd reflectTerm.read))
  large ordinary

theorem proofTyped (Γ : Env) : Judges Γ proof rule.read := by
  have ind : Judges Γ (shift 1 (indEquiv 0).read) (indEquivType 1).read := indEquivTyped.closed 1 Γ
  have p : Judges Γ preTerm.read (Expr.fn (indEquivType 1).read preRule.read) :=
    preChecked.closed 0 Γ
  have r : Judges Γ reflectTerm.read (Expr.fn (indEquivType 1).read reflectRule.read) :=
    reflectChecked.closed 0 Γ
  have s : Judges Γ hereTerm.read (Expr.fn (indEquivType 1).read hereRule.read) :=
    hereChecked.closed 0 Γ
  have ext := functionExtensionality Γ 1
  have l : Judges Γ largeTerm.read (Expr.fn (qinvType 1).read
      ((extType 1).read.fn largeRule.read)) := largeChecked.closed 0 Γ
  have b : Judges Γ standardTerm.read (Expr.fn (sectionType 1).read
      ((extType 1).read.fn (hereRule.read.fn standard.read))) := standardChecked.closed 0 Γ
  have t : Judges Γ term.read (preRule.read.fn (reflectRule.read.fn
      (largeRule.read.fn (standard.read.fn rule.read)))) := termChecked.closed 0 Γ
  have u := ((l.applyFn (qinv Γ 1)).applyFn ext)
  have v := ((b.applyFn (sectionTyped Γ 1)).applyFn ext).applyFn (s.applyFn ind)
  exact (((t.applyFn (p.applyFn ind)).applyFn (r.applyFn ind)).applyFn u).applyFn v

end RSTT.FlatParameters.Derivation.SmallPower
