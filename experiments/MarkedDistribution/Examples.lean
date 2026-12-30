import FlatParameters.MarkedDisplay

namespace RSTT.FlatParameters.MarkedExamples
open TT TT.Form Derivation
set_option maxRecDepth 35000
set_option maxHeartbeats 3600000

variable (Γ : Env)

example : Judges Γ Distribute.lawOp ((all (U 0) fun i => all (arr i (U 0)) fun a =>
    all (all i fun j => arr (app a j) (U 0)) fun d =>
      eq (all i fun j => Form.sum (app a j) (app (app d j)))
         (Form.sum (all i (app a)) fun f => all i fun j => app (app d j) (app f j))) 0) :=
  Distribute.lawTyped Γ

example : Judges Γ MarkDistribution.fiberOp ((all (U 0) fun w => all (U 0) fun a =>
    all (U 0) fun b => all (arr a b) fun f => all b fun x => all (Form.fiber a f x) fun t =>
      eq (MarkDistribution.mark w a (fst t))
        (Form.sum (MarkDistribution.mark w b x) fun m =>
          MarkDistribution.under w b (lam b (Form.fiber a f)) x t (fst m) (snd m))) 0) :=
  MarkDistribution.fiberTyped Γ

example : Judges Γ MarkDistribution.displayOp ((all (U 0) fun w => all (U 0) fun q =>
    all (U 0) fun a => all (arr a (U 0)) fun d =>
    let h := Form.sum a fun x => arr q (app d x)
    all h fun z =>
      eq (MarkDistribution.mark w h z)
        (Form.sum (MarkDistribution.mark w a (fst z)) fun m => all q fun u =>
          MarkDistribution.under w a d (fst z) (app (snd z) u) (fst m) (snd m))) 0) :=
  MarkDistribution.displayTyped Γ

end RSTT.FlatParameters.MarkedExamples
