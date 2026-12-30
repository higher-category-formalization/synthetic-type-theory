import FlatParameters.HornCoherent
import FlatParameters.HornOpen
import FlatParameters.Paths

/-! Open composable arrows. The corner equation compares two paths
with common source F(edge01 1) and target y(0). -/
namespace RSTT.FlatParameters.Derivation.Seam
open TT
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

def vertexMap (f : Expr) :=
  let r := Form.le Form.lo Form.hi 0
  let z := TT.triangleAt Form.hi Form.lo (fun _ => .var 0) 0
  Expr.bind .lam r (.two .app (f.wk 0) z)

def exchange (a x y p f i j : Expr) :=
  let u := Expr.two .app f (.two .app (TT.edge01 0) (.basic .hi))
  let v := Expr.two .app f (.two .app (TT.edge12 0) (.basic .lo))
  let w := Expr.two .app y (.basic .lo)
  Expr.two .ident
    (concat 0 a u (.two .app x (.basic .hi)) w (.two .app i (.basic .hi)) p)
    (concat 0 a u v w (.two .ap (vertexMap f) (compareOrder 0)) (.two .app j (.basic .lo)))

def upperData (a x y p f i : Expr) :=
  Expr.bind .sigma (Horn.alongEdge (TT.edge12 0) f y)
    (exchange (a.wk 0) (x.wk 0) (y.wk 0) (p.wk 0) (f.wk 0) (i.wk 0) (.var 0))

def sides (a x y p f : Expr) :=
  Expr.bind .sigma (Horn.alongEdge (TT.edge01 0) f x)
    (upperData (a.wk 0) (x.wk 0) (y.wk 0) (p.wk 0) (f.wk 0) (.var 0))

def witness (a x y p : Expr) :=
  Expr.bind .sigma ((TT.simplex 0).fn a)
    (sides (a.wk 0) (x.wk 0) (y.wk 0) (p.wk 0) (.var 0))

theorem sub_vertexMap (s : Sub) (f : Expr) :
    sub s (vertexMap f) = vertexMap (sub s f) := by
  simp only [vertexMap,sub,sub_wk]; rfl

theorem sub_exchange (s : Sub) (a x y p f i j : Expr) :
    sub s (exchange a x y p f i j) =
      exchange (sub s a) (sub s x) (sub s y) (sub s p) (sub s f) (sub s i) (sub s j) := by
  simp only [exchange,sub,concat_sub,sub_vertexMap]; rfl

theorem sub_upperData (s : Sub) (a x y p f i : Expr) :
    sub s (upperData a x y p f i) =
      upperData (sub s a) (sub s x) (sub s y) (sub s p) (sub s f) (sub s i) := by
  simp only [upperData,sub,Horn.sub_alongEdge,sub_wk,sub_exchange]; rfl

theorem sub_sides (s : Sub) (a x y p f : Expr) :
    sub s (sides a x y p f) =
      sides (sub s a) (sub s x) (sub s y) (sub s p) (sub s f) := by
  simp only [sides,sub,Horn.sub_alongEdge,sub_wk,sub_upperData]; rfl

theorem sub_witness (s : Sub) (a x y p : Expr) :
    sub s (witness a x y p) = witness (sub s a) (sub s x) (sub s y) (sub s p) := by
  simp only [witness,sub,sub_fn,sub_wk,sub_sides]; rfl

def withPair (a x y : Expr) := Expr.bind .pi (Horn.matching x y)
  (witness (a.wk 0) (x.wk 0) (y.wk 0) (.var 0))
def withFirst (a x : Expr) := Expr.bind .pi a.power (withPair (a.wk 0) (x.wk 0) (.var 0))
def withType (a : Expr) := (Horn.segalType a).fn (.bind .pi a.power (withFirst (a.wk 0) (.var 0)))

theorem sub_withPair (s : Sub) (a x y : Expr) :
    sub s (withPair a x y) = withPair (sub s a) (sub s x) (sub s y) := by
  simp only [withPair,sub,Horn.sub_matching,sub_wk,sub_witness]; rfl
theorem sub_withFirst (s : Sub) (a x : Expr) :
    sub s (withFirst a x) = withFirst (sub s a) (sub s x) := by
  simp only [withFirst,Expr.power,sub,sub_fn,sub_wk,sub_withPair]; rfl
theorem sub_withType (s : Sub) (a : Expr) :
    sub s (withType a) = withType (sub s a) := by
  simp only [withType,Expr.power,sub,sub_fn,sub_wk,sub_withFirst,Horn.sub_segalType]; rfl

def extend (a s x y p : Expr) := Expr.two .app (evaluate (evaluate fill a s) x y) p

variable {Γ : Env} {a s x y p z : Expr}

theorem extendTyped (ha : Judges Γ a (.univ 0)) (hs : Judges Γ s (Horn.segalType a))
    (hx : Judges Γ x a.power) (hy : Judges Γ y a.power) (hp : Judges Γ p (Horn.matching x y)) :
    Judges Γ (extend a s x y p) (witness a x y p) := by
  have k : Judges Γ fill (.bind .pi (.univ 0) (withType (.var 0))) := fillTyped Γ
  have h := k.app ha
  rw [← sub_replace,sub_withType] at h
  change Judges Γ _ (withType a) at h
  have v := (h.applyFn hs).app hx
  rw [← sub_replace,sub_withFirst,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (withFirst a x) at v
  have u := v.app hy
  rw [← sub_replace,sub_withPair] at u
  simp only [sub_replace,Expr.sub_wk] at u
  change Judges Γ _ (withPair a x y) at u
  have r := u.app hp
  rw [← sub_replace,sub_witness] at r
  simp only [sub_replace,Expr.sub_wk] at r
  exact r

theorem sub_extend (r : Sub) (a s x y p : Expr) :
    sub r (extend a s x y p) = extend (sub r a) (sub r s) (sub r x) (sub r y) (sub r p) := by
  simp only [extend,evaluate,sub,constSub r (fillTyped .empty)]

def triangle (z : Expr) := Expr.one .fst z
def firstPath (z : Expr) := Expr.one .fst (.one .snd z)
def secondPath (z : Expr) := Expr.one .fst (.one .snd (.one .snd z))
def cornerPath (z : Expr) := Expr.one .snd (.one .snd (.one .snd z))

theorem triangleOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (triangle z) ((TT.simplex 0).fn a) := .fst hz

theorem sidesOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (.one .snd z) (sides a x y p (triangle z)) := by
  have h := Judges.snd hz
  rw [← sub_replace,sub_sides] at h
  simp only [sub_replace,Expr.sub_wk] at h
  exact h

theorem firstOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (firstPath z) (Horn.alongEdge (TT.edge01 0) (triangle z) x) := .fst (sidesOf hz)

theorem upperOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (.one .snd (.one .snd z)) (upperData a x y p (triangle z) (firstPath z)) := by
  have h := Judges.snd (sidesOf hz)
  rw [← sub_replace,sub_upperData] at h
  simp only [sub_replace,Expr.sub_wk] at h
  exact h

theorem secondOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (secondPath z) (Horn.alongEdge (TT.edge12 0) (triangle z) y) := .fst (upperOf hz)

theorem cornerOf (hz : Judges Γ z (witness a x y p)) :
    Judges Γ (cornerPath z) (exchange a x y p (triangle z) (firstPath z) (secondPath z)) := by
  have h := Judges.snd (upperOf hz)
  rw [← sub_replace,sub_exchange] at h
  simp only [sub_replace,Expr.sub_wk] at h
  exact h

end RSTT.FlatParameters.Derivation.Seam
