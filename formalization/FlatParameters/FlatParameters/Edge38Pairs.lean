import FlatParameters.Diagram38Fibers

/-! Test monicity against the universal pair of elements in a common fiber. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT
set_option maxRecDepth 27000
set_option maxHeartbeats 3800000

namespace Pairs
open TT.Form TT.Induction Disjunction
def over (a f y : Form) := Form.prod (Form.fiber a f y) (Form.fiber a f y)
def base (a b f : Form) := Form.sum b (over a f)
def proj (a b f : Form) := lam (base a b f) fst
def sections (a b f : Form) := all (base a b f) fun p => Form.fiber a f (app (proj a b f) p)
def left (a b f : Form) := lam (base a b f) fun p => fst (snd p)
def right (a b f : Form) := lam (base a b f) fun p => snd (snd p)
def law (a b f : Form) := all b fun y =>
  let s := Form.fiber a f y
  all s fun u => all s fun v => eq u v
def data (k : Disjunction.Binder) (c : Form → Form → Form → Form) :=
  k (U 1) fun a => k (U 1) fun b => k (arr a b) (c a b)
def term := data lam fun a b f => lam (eq (left a b f) (right a b f)) fun p =>
  lam b fun y =>
  let s := Form.fiber a f y
  lam s fun u => lam s fun v =>
    let z := pair (base a b f) y (pair (over a f y) u v)
    ap (lam (sections a b f) fun t => app t z) p

open MarkedRows.Variables (valid checkOpen)
def A := free 0
def B := free 1
def F := free 2
def scope := ([arr A B 2,U 1 1,U 1 0] : List Expr).foldr (fun y s => Scope.bind s y) Scope.empty
def X := base A B F
def P := proj A B F
def S := sections A B F
def L := left A B F
def R := right A B F
def H := arr (eq L R) (law A B F)
theorem xChecked : Every scope.env (X 3) (.univ 1) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem pChecked : Every scope.env (P 3) (arr X B 3) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem lChecked : Every scope.env (L 3) (S 3) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem rChecked : Every scope.env (R 3) (S 3) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem hChecked : Every scope.env (three term A B F 3) (H 3) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
end Pairs

variable {Γ : Env} {a b f : Expr}
open Transpose (add)
def args (a b f : Expr) := add (add (add (fun _ => .univ 0) a) b) f
theorem assigned (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) : SubOK Pairs.scope.env Γ (args a b f) := by
  unfold Pairs.scope args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ _ (sub _ ((Expr.var 1).fn (.var 0)))
    rw [sub_fn]; exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ hb
  refine @Transpose.extend _ _ _ _ .plain _ ?_ ha
  intro i t ρ e
  cases e.1

def test (a b f : Expr) := sub (args a b f) (Pairs.X 3)
def baseMap (a b f : Expr) := sub (args a b f) (Pairs.P 3)
section
variable (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1)) (hf : Judges Γ f (a.fn b))
include ha hb hf
theorem testTyped : Judges Γ (test a b f) (.univ 1) :=
  MarkedRows.fromOpen (σ:=Pairs.scope) (assigned ha hb hf) Pairs.xChecked
theorem baseTyped : Judges Γ (baseMap a b f) ((test a b f).fn b) := by
  have h := MarkedRows.fromOpen (σ:=Pairs.scope) (assigned ha hb hf) Pairs.pChecked
  change Judges Γ _ (sub _ ((Pairs.X 3).fn (.var 1))) at h
  rw [sub_fn] at h
  exact h

end

/-- Use the two projected sections at the universal pair. Unboxing
    their equality gives a path before evaluating at an arbitrary pair. -/
theorem detect (ha : Judges (Γ.lock .flat) a (.univ 1)) (hb : Judges (Γ.lock .flat) b (.univ 1))
    (hf : Judges (Γ.lock .flat) f (a.fn b)) {t : Expr}
    (ht : Judges Γ t (Test.prop (.one .flat
      (fiber ((test a b f).fn a) (FlatParameters.post (test a b f) a f) (baseMap a b f))))) :
    ∃ p, Judges Γ p (Detection.embedding a b f) := by
  let s := args a b f
  let x := test a b f
  let g := baseMap a b f
  let d := Transpose.lifts x a f g
  let r := fiber (x.fn a) (FlatParameters.post x a f) g
  have h : SubOK Pairs.scope.env (Γ.lock .flat) s := assigned ha hb hf
  have l := MarkedRows.fromOpen (σ:=Pairs.scope) h Pairs.lChecked
  have u := MarkedRows.fromOpen (σ:=Pairs.scope) h Pairs.rChecked
  have c := MarkedRows.fromOpen (σ:=Pairs.scope) h Pairs.hChecked
  change Judges (Γ.lock .flat) _ (sub s (Transpose.lifts (Pairs.X 3) (.var 2) (.var 0) (Pairs.P 3))) at l u
  rw [Transpose.sub_lifts] at l u
  change Judges (Γ.lock .flat) _ (sub s ((Expr.two .ident (Pairs.L 3) (Pairs.R 3)).fn
    (Detection.embedding (.var 2) (.var 1) (.var 0)))) at c
  rw [sub_fn,sub,Detection.sub_embedding] at c
  have hx := testTyped ha hb hf
  have hg := baseTyped ha hb hf
  have hd : Judges (Γ.lock .flat) d (.univ 1) := Transpose.liftsTyped hx ha hb hf hg
  have hr : Judges (Γ.lock .flat) r (.univ 1) := fiberTyped (hx.fn ha) (hx.fn hb) (hx.post ha hf) hg
  have e := Transpose.atParametersTyped hx ha hb hf hg
  have prop := Test.pullTyped (.flat hd) (.flat hr) (FlatEquiv.mapTyped hd hr e) ht
  have p := Test.applyProp prop (.introFlat l) (.introFlat u)
  have out : Judges Γ (TotalContraction.extract d) ((Expr.one .flat d).fn d) :=
    .lam (.flat hd) (.out .here)
  have q := out.ap (.introFlat l) (.introFlat u) p
  exact ⟨_,c.fromLock.applyFn (q.conv (.ident hd.fromLock l.fromLock u.fromLock) (.two (.trans .beta .extract) (.trans .beta .extract)))⟩

end RSTT.FlatParameters.Derivation.Edge38
