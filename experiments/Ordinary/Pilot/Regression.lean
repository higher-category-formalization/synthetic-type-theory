import Pilot.Example

/-!
Substitute through two dependent declarations and through a gluing
whose overlap is an instance of (2.2). Every expected endpoint and
type below is written out independently of the substitution operation.
-/
open RSTT RSTT.Simplicial
namespace Pilot.Example

def Θ : Ctx 2 1 := Ctx.nil.snoc (F s)
def target : D base Θ .ctx := .snoc (.nil valid) (formed hs (.nil valid))

def tag : Tm 2 1 := paint s (.var 0)
def tagged : D base Θ (.tm tag (F s)) :=
  painted hs target (target.lookup 0) (.var target 0)

def tuple : Sub 2 3 1 :=
  Fin.cases (.refl (.refl tag)) (Fin.cases (.refl tag) (fun _ => tag))

def assigned : Fits base (X s) Θ tuple where
  target := target
  vars i := by
    cases i using Fin.cases with
    | zero => exact .introId (.introId tagged)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .introId tagged
      | succ i =>
        cases i using Fin.cases with
        | zero => exact tagged
        | succ j => exact Fin.elim0 j

/-- Stop after the first use of (*) to inspect the two changed declarations. -/
def partialCtx : Ctx 2 3 :=
  (Θ.snoc (G s tag)).snoc (H s (paint s (.var 1)) (.var 0))

def partialTy : Ty 2 3 := K s (paint s (.var 2)) (.var 1) (.var 0)

def firstStep : D base partialCtx (.eq (body s) (body t) partialTy) :=
  let tail := Over.snoc (Over.snoc
    (Over.nil (Γ := Θ.snoc (F s)) (Θ := Θ) (σ := Sub.one tag))
    (G s (.var 0))) (H s (.var 1) (.var 0))
  D.star tagged tail (specialized.prepend target)

def partialWF : D base partialCtx .ctx := firstStep.regular.ctx
theorem changed : partialCtx ≠ X s ∧ partialTy ≠ R s := by
  constructor <;> intro h <;> cases h

def result : Ty 2 1 := K s tag (.refl tag) (.refl (.refl tag))
def output (p : Point sig 2) : Tm 2 1 := paint p (.refl (.refl (.refl tag)))

def simultaneous : D base Θ (.eq (output s) (output t) result) :=
  specialized.replaceEq assigned

def checkedRhs : D base Θ (.tm (output t) result) :=
  simultaneous.regular.out.2.2

/-- The two branches differ. The overlap proof uses point equality. -/
def joined : D base (X s)
    (.tm (.glue (le s zero) (le zero s) (body s) (body t)) (R s)) :=
  let h := cover (B := base) valid hs
  let r := specialized.regular
  .glue h r.out.1 (r.out.2.1.addHyp r.ctx (leftForm h))
    (r.out.2.2.addHyp r.ctx (rightForm h)) (specialized.addHyp r.ctx (overlapForm h))

def substitutedGlue : D base Θ
    (.tm (.glue (le s zero) (le zero s) (output s) (output t)) result) :=
  joined.replace assigned

/-- Now substitute into an equality whose tree already contains (*). -/
def again : D base Θ (.eq (output s) (output t) result) :=
  simultaneous.replaceEq ⟨target, fun i => by rw [Ty.sub_id]; exact .var target i⟩

end Pilot.Example
