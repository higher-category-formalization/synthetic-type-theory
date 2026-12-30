import FlatParameters.HornVertex
import FlatParameters.HornCompatible

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Specialize the overlap equation to the actual common vertex. -/

def both (a b e m t x y h f : Form) :=
  all (tri a m) fun u => pathPair b e t x y h u (app f u)

def alongOrder (a b e m f : Form) :=
  lam (ord m b e) fun i => app f (Horn.atPoint a m e b i)

def topAt (a b e m d : Form) := lam (ord m b e) fun j =>
  app (fst (app d (Horn.atPoint a m e b j))) (refl e)
def botAt (a b e m d i : Form) :=
  app (fst (snd (app d (Horn.atPoint a m e b i)))) (refl b)

def actual :=
  lam vertexType fun v =>
  frame lam fun a b e m _ => arrows lam a b e fun t x y h =>
  lam (arr (tri a m) t) fun f => lam (both a b e m t x y h f) fun d =>
  lam (ord m b e) fun i => lam (ord m b e) fun j => lam (eq i j) fun q =>
    let k := six v (ord m b e) t (alongOrder a b e m f) (app x e) (app y b) h
    let c := two (snd (snd (app d (Horn.atPoint a m e b i)))) (refl e) (refl b)
    six k (topAt a b e m d) i j q (botAt a b e m d i) c

def actualType :=
  frame all fun a b e m _ => arrows all a b e fun t x y h =>
  all (arr (tri a m) t) fun f => all (both a b e m t x y h f) fun d =>
  all (ord m b e) fun i => all (ord m b e) fun j => all (eq i j) fun q =>
    cornerLaw t (app x e) (app y b) h (alongOrder a b e m f) i j q
      (app (topAt a b e m d) j) (botAt a b e m d i)

theorem actualChecked : Every .empty (actual 0) (arr vertexType actualType 0) :=
  validate (by unfold accepts; decide +kernel)

def atCorner := app actual vertex
theorem atCornerChecked : Every .empty (atCorner 0) (actualType 0) :=
  actualChecked.app vertexReady

end RSTT.FlatParameters.Derivation.Seam
