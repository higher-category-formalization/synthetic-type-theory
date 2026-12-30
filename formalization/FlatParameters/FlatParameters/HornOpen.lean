import FlatParameters.HornDiagonal
import FlatParameters.FiberComparison.Equivalences
import FlatParameters.Stability
import FlatParameters.Closed
import FlatParameters.PullSubstitution

/-! Application of the Segal filler to open data. All shape expressions
are the ones from TriangulatedSyntax.Shapes. -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def segalType (a : Expr) := invertible ((TT.simplex 0).fn a) ((TT.horn 0).fn a)
  (pre (TT.horn 0) (TT.simplex 0) a (TT.incl 0))

def product (a b : Expr) := Expr.bind .sigma a (b.wk 0)
def alongEdge (e f g : Expr) := Expr.bind .pi (.basic .interval)
  (.two .ident (.two .app (f.wk 0) (.two .app (e.wk 0) (.var 0))) (.two .app (g.wk 0) (.var 0)))
def matching (x y : Expr) := Expr.two .ident (.two .app x (.basic .hi)) (.two .app y (.basic .lo))
def edges (f x y : Expr) := product (alongEdge (TT.edge01 0) f x) (alongEdge (TT.edge12 0) f y)
def longSide (f : Expr) := after (.basic .interval) f (TT.diagonal 0)
def ends (f x y : Expr) :=
  product (.two .ident (.two .app (longSide f) (.basic .lo)) (.two .app x (.basic .lo)))
    (.two .ident (.two .app (longSide f) (.basic .hi)) (.two .app y (.basic .hi)))
def sidePaths (f x y : Expr) := product (edges f x y) (ends f x y)
def witness (a x y : Expr) := Expr.bind .sigma ((TT.simplex 0).fn a)
  (sidePaths (.var 0) (x.wk 0) (y.wk 0))

theorem sub_segalType (s : Sub) (a : Expr) : sub s (segalType a) = segalType (sub s a) := by
  simp only [segalType,sub_invertible,sub_fn,sub_pre]; rfl

theorem sub_matching (s : Sub) (x y : Expr) :
    sub s (matching x y) = matching (sub s x) (sub s y) := rfl

theorem sub_product (s : Sub) (a b : Expr) : sub s (product a b) = product (sub s a) (sub s b) := by
  simp only [product,sub,sub_wk]

theorem sub_alongEdge (s : Sub) (e f g : Expr) :
    sub s (alongEdge e f g) = alongEdge (sub s e) (sub s f) (sub s g) := by
  simp only [alongEdge,sub,sub_wk]; rfl

theorem sub_sidePaths (s : Sub) (f x y : Expr) :
    sub s (sidePaths f x y) = sidePaths (sub s f) (sub s x) (sub s y) := by
  simp only [sidePaths,edges,ends,longSide,sub_product,sub_alongEdge,sub,sub_after]; rfl

theorem sub_witness (s : Sub) (a x y : Expr) :
    sub s (witness a x y) = witness (sub s a) (sub s x) (sub s y) := by
  simp only [witness,sub,sub_fn,sub_sidePaths,sub_wk]; rfl

def withPair (a x y : Expr) := (matching x y).fn (witness a x y)
def withFirst (a x : Expr) := Expr.bind .pi a.power (withPair (a.wk 0) (x.wk 0) (.var 0))
def withType (a : Expr) := (segalType a).fn (.bind .pi a.power (withFirst (a.wk 0) (.var 0)))

theorem sub_withPair (s : Sub) (a x y : Expr) :
    sub s (withPair a x y) = withPair (sub s a) (sub s x) (sub s y) := by
  simp only [withPair,sub_fn,sub_matching,sub_witness]
theorem sub_withFirst (s : Sub) (a x : Expr) :
    sub s (withFirst a x) = withFirst (sub s a) (sub s x) := by
  simp only [withFirst,Expr.power,sub,sub_fn,sub_wk,sub_withPair]; rfl
theorem sub_withType (s : Sub) (a : Expr) :
    sub s (withType a) = withType (sub s a) := by
  simp only [withType,Expr.power,sub,sub_fn,sub_wk,sub_withFirst,sub_segalType]; rfl

def extend (a s x y p : Expr) := Expr.two .app (evaluate (evaluate fillWithDiagonal a s) x y) p

variable {Γ : Env} {a s x y p : Expr}

theorem extendTyped (ha : Judges Γ a (.univ 0)) (hs : Judges Γ s (segalType a))
    (hx : Judges Γ x a.power) (hy : Judges Γ y a.power) (hp : Judges Γ p (matching x y)) :
    Judges Γ (extend a s x y p) (witness a x y) := by
  have k : Judges Γ fillWithDiagonal (.bind .pi (.univ 0) (withType (.var 0))) :=
    fillWithDiagonalTyped Γ
  have h := k.app ha
  rw [← sub_replace,sub_withType] at h
  change Judges Γ _ (withType a) at h
  have v := (h.applyFn hs).app hx
  rw [← sub_replace,sub_withFirst,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (withFirst a x) at v
  have u := v.app hy
  rw [← sub_replace,sub_withPair] at u
  simp only [sub_replace,Expr.sub_wk] at u
  exact u.applyFn hp

theorem sub_extend (r : Sub) (a s x y p : Expr) :
    sub r (extend a s x y p) = extend (sub r a) (sub r s) (sub r x) (sub r y) (sub r p) := by
  simp only [extend,evaluate,sub,constSub r (fillWithDiagonalTyped .empty)]

variable {z f g u v : Expr}

theorem triangleOf (hz : Judges Γ z (witness a x y)) :
    Judges Γ (.one .fst z) ((TT.simplex 0).fn a) := .fst hz

theorem pathsOf (hz : Judges Γ z (witness a x y)) :
    Judges Γ (.one .snd z) (sidePaths (.one .fst z) x y) := by
  have h := Judges.snd hz
  rw [← sub_replace,sub_sidePaths] at h
  simp only [sub_replace,Expr.sub_wk] at h
  exact h

theorem firstOf (hz : Judges Γ z (product u v)) : Judges Γ (.one .fst z) u := .fst hz

theorem secondOf (hz : Judges Γ z (product u v)) : Judges Γ (.one .snd z) v := by
  have h := Judges.snd hz
  rw [Expr.sub_wk] at h
  exact h

theorem longSideTyped (hf : Judges Γ f ((TT.simplex 0).fn a)) : Judges Γ (longSide f) a.power := by
  have d : Judges Γ (TT.diagonal 0) ((Form.I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Γ
  exact Judges.after (.basic .interval) hf d

theorem edgesOf (hz : Judges Γ z (witness a x y)) :
    Judges Γ (.one .fst (.one .snd z)) (edges (.one .fst z) x y) := firstOf (pathsOf hz)

theorem endsOf (hz : Judges Γ z (witness a x y)) :
    Judges Γ (.one .snd (.one .snd z)) (ends (.one .fst z) x y) := secondOf (pathsOf hz)

theorem alongAt {i e : Expr} (hu : Judges Γ u (alongEdge e f g))
    (hi : Judges Γ i (.basic .interval)) :
    Judges Γ (.two .app u i) (.two .ident (.two .app f (.two .app e i)) (.two .app g i)) := by
  have h := hu.app hi
  simp only [Expr.subst,Expr.sub_wk] at h
  exact h

end RSTT.FlatParameters.Derivation.Horn
