import FlatParameters.FlatEquiv

/-! Expose both ends of transposition through ordinary equivalences
available in the locked context. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y d f h u v s t : Expr} {i j k m n : Nat}

def upperFiber (x y d f h : Expr) :=
  fiber (x.fn (.one .repr d)) (postR x d y.power f) (after x (unitAt y) h)

def lowerFiber (x d f h : Expr) :=
  fiber (x.power.fn d) (postPower x d f) (powMap x h)

def sections (i j k m n : Nat) (x y d f h u v s t : Expr) :=
  let l := max (max k i) (max k j)
  let a := upperFiber x y d f h
  let b := lowerFiber x d f h
  let before := FlatEquiv.map m l u a s
  let last := FlatEquiv.map l n b v (Equiv.symm n l v b t)
  let w := comparison i j k x y d f h
  let u' := Expr.one .flat u
  let v' := Expr.one .flat v
  Equiv.compose m n u' (.one .flat a) v' before
    (Equiv.compose l n (.one .flat a) (.one .flat b) v' w last)

section
variable (hd : Judges (Γ.lock flat) d (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ j))
    (hf : Judges (Γ.lock flat) f (d.fn y.power))
    (hx : Judges (Γ.lock flat) x (.univ k))
    (hh : Judges (Γ.lock flat) h (x.fn y))
include hd hy hf hx hh

theorem upperFiberTyped :
    Judges (Γ.lock flat) (upperFiber x y d f h) (.univ (max (max k i) (max k j))) :=
  fiberTyped (hx.fn (.reprT hd.again)) (hx.fn (.reprT hy.power.again))
    (postRTyped hd.again hy.power.again hf.again hx) (hx.after (unitTyped hy.again) hh)

theorem lowerFiberTyped :
    Judges (Γ.lock flat) (lowerFiber x d f h) (.univ (max (max k i) (max k j))) :=
  fiberTyped (hx.power.fn hd) (hx.power.fn hy.power) (hx.power.post hd hf) (powerAction hx hh)

theorem sectionsTyped (hu : Judges (Γ.lock flat) u (.univ m))
    (hv : Judges (Γ.lock flat) v (.univ n))
    (hs : Judges (Γ.lock flat) s (equivType u (upperFiber x y d f h)))
    (ht : Judges (Γ.lock flat) t (equivType v (lowerFiber x d f h))) :
    Judges Γ (sections i j k m n x y d f h u v s t) (equivType (.one .flat u) (.one .flat v)) := by
  have a := upperFiberTyped hd hy hf hx hh
  have b := lowerFiberTyped hd hy hf hx hh
  have first := FlatEquiv.mapTyped hu a hs
  have last := FlatEquiv.mapTyped b hv (Equiv.symmTyped hv b ht)
  have middle := comparisonTyped hd hy hf hx hh
  exact Equiv.composeTyped (.flat hu) (.flat a) (.flat hv) first
    (Equiv.composeTyped (.flat a) (.flat b) (.flat hv) middle last)

end
end RSTT.FlatParameters.Transpose
