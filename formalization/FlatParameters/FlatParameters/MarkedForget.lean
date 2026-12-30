import FlatParameters.MarkedLabel

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Marked
open Script Sorting Segment

def display (n : Nat) (a u b x k : Script) :=
  piT a fun i => arr (app k i) (Limits.anchored n a u b x i)
def underlying (a k f : Script) :=
  lam a fun i => lam (app k i) fun w => fst (bin f i w)
def witness (b f t : Script) := app (snd (bin f b t)) (refl b)

def forgetArgs (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  AnchoredSections.parameters n d fun a u b x =>
    d (arr a (U n)) fun c => d (Segment.sections a c) fun l =>
    d (access b c l) fun q => d (display n a u b x c) fun f =>
    d (Segment.sections a c) (k a u b x c l q f)

def decode (n : Nat) (a u b x c l q f w : Script) :=
  Segment.read n a u b (underlying a c f) l x (witness b f (app l b)) q w

def readOver (n : Nat) (a u b x f w : Script) :=
  app (AnchoredSections.collect n a u b x) (sample a f w)
def forgetType (n : Nat) := forgetArgs n piT fun a u b x c l q f w =>
  path (decode n a u b x c l q f w) (readOver n a u b x f w)

def rawForget (n : Nat) := forgetArgs n piT fun a u b x c l q f w =>
    let g := app (underlying a c f) b
    let h := lam (app c b) (witness b f)
    let t := sample a (underlying a c f) w
    let d := lam (path (app t b) x) (tag a u b x t)
    let y := Vertical.move n (app u b) (app g (app l b)) (app g (app w b))
      (ap g (app q (app w b))) x (app h (app l b))
    path (app d y) (app d (app h (app w b)))
def onMark (n : Nat) (op : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  AnchoredSections.parameters n op fun a u b x =>
  op (Segment.sections a u) fun t => op (path (app t b) x) fun r =>
  op (path (app t b) x) fun v => op (path r v) (body a u b x t r v)
def actType (n : Nat) := onMark n piT fun a u b x t r v _ =>
  let d := lam (path (app t b) x) (tag a u b x t)
  path (app d r) (app d v)
def act (n : Nat) := onMark n lam fun a u b x t _ _ p =>
  ap (lam (path (app t b) x) (tag a u b x t)) p

def forgetBody (n : Nat) := lam (labelType n) fun j => lam (actType n) fun m =>
  forgetArgs n lam fun a u b x c l q f w =>
    let g := app (underlying a c f) b
    let h := lam (app c b) (witness b f)
    let z := bin (bin (bin (bin j (app c b) (app u b)) g x) h (app l b)) (app w b) (app q (app w b))
    let t := sample a (underlying a c f) w
    let y := Vertical.move n (app u b) (app g (app l b)) (app g (app w b))
      (ap g (app q (app w b))) x (app h (app l b))
    bin (bin (bin (bin m a u) b x) t y) (app h (app w b)) z
def forgetInputs (n : Nat) := arr (labelType n) (arr (actType n) (rawForget n))
theorem forgetBodyTyped : Every .empty (forgetBody 0).read (forgetInputs 0).read :=
  verified (t := forgetBody 0) (a := forgetInputs 0) 80 (by unfold derivable; decide +kernel)


theorem actTyped : Every .empty (act 0).read (actType 0).read :=
  verified (t:=act 0) (a:=actType 0) 80 (by unfold derivable; decide +kernel)
def forget := bin (forgetBody 0) (label 0) (act 0)
theorem forgetSort : Every .empty (forgetType 0).read (.univ 1) :=
  verified (t:=forgetType 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem forgetBeta : Conv (rawForget 0).read (forgetType 0).read := by
  iterate 9 apply Conv.bind (Conv.refl _)
  apply Conv.two
  · exact .trans .beta (.pack (.refl _) (.refl _)
      (.two (.two (.two (.refl _) .beta) (.refl _)) (.refl _)))
  · refine .trans .beta (.trans ?_ (.symm .beta))
    exact .pack (.refl _) (.bind (.refl _) (.trans (.two .beta (.refl _))
      (.trans .beta (.symm (.one .beta))))) (.trans .beta (.symm (.two (.one .beta) (.refl _))))

theorem forgetTyped : Every .empty forget.read (forgetType 0).read :=
  ((forgetBodyTyped.app labelTyped).app actTyped).conv forgetSort forgetBeta
end Marked
end RSTT.FlatParameters.Derivation
