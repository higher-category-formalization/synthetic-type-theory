import TriangulatedSyntax.Roundtrip

namespace RSTT.TT
namespace Expr
theorem wk_wk (x : Expr) {m n : Nat} (h : m ≤ n) :
    wk (n+1) (wk m x) = wk m (wk n x) := by
  induction x generalizing m n <;> simp only [wk]
  case var =>
    congr 1; repeat' split
    all_goals omega
  case bind i j => rw [i h,j (Nat.succ_le_succ h)]
  case one i => rw [i h]
  case two i j => rw [i h,j h]
  case pack i j k => rw [i h,j h,k h]
theorem sub_wk (x y : Expr) (k : Nat) :
    subst k y (wk k x) = x := by
  induction x generalizing k y <;> simp only [wk,subst]
  case var i =>
    by_cases h : i < k
    · simp [h, Nat.ne_of_lt h]
    · simp [h, show i+1 ≠ k by omega,show ¬i+1 < k by omega]
  case bind i j => rw [i,j]
  case one i => rw [i]
  case two i j => rw [i,j]
  case pack i j l => rw [i,j,l]
end Expr

variable {g : Context} {x y d r f p : Expr} {i j : Nat}

theorem fiber_typed (hd : Has [] d (.univ i)) (hr : Has [] r (.univ j))
    (hf : Has [] f (Expr.fn d r))
    (hy' : Has (d::g) (y.wk 0) r) :
    Has g (inverseImage d f y) (.univ (max i j)) := by
  have z : Has (d::g) (.var 0) d := .var (by rw [lookup,Expr.constant_wk hd.scope])
  exact .sigma hd.closed (.ident hr.closed (hf.closed.applyClosed z hr) hy')

theorem contracts (hd : Has [] d (.univ i)) (hf : Has [] f (Expr.fn d r))
    (hp : Has [] p (invertible d r f)) (hy : Has g y r) :
    Has g (.two .app p y) (contraction (inverseImage d f y)) := by
  have k := hp.closed.app hy
  simp only [contraction,inverseImage, Expr.wk, Expr.subst, Expr.constant_wk hd.scope,
    Expr.constant_wk hf.scope, Expr.constant_sub hd.scope, Expr.constant_sub hf.scope,
    Nat.reduceAdd,Nat.reduceSub, Nat.reduceLT, beq_self_eq_true,ite_true,ite_false,
    Nat.reduceBEq,Bool.false_eq_true] at k ⊢
  rw [Expr.wk_wk y (Nat.le_refl 0)]
  exact k

def chosen (p y : Expr) := Expr.one .fst (.two .app p y)
def inverseTerm (p y : Expr) := Expr.one .fst (chosen p y)
def counitPath (p y : Expr) := Expr.one .snd (chosen p y)

theorem rightLaw (hd : Has [] d (.univ i)) (hf : Has [] f (Expr.fn d r))
    (hp : Has [] p (invertible d r f)) (hy : Has g y r) :
    Has g (counitPath p y) (.two .ident (.two .app f (inverseTerm p y)) y) := by
  have z := Has.snd (Has.fst (contracts hd hf hp hy))
  simp only [Expr.subst, Expr.constant_sub hf.scope, Expr.sub_wk] at z
  exact z

theorem fiberLaw (hd : Has [] d (.univ i)) (hf : Has [] f (Expr.fn d r))
    (hp : Has [] p (invertible d r f)) (hy : Has g y r)
    (v : Has g x (inverseImage d f y)) :
    Has g (.two .app (.one .snd (.two .app p y)) x) (.two .ident (chosen p y) x) := by
  have z := Has.snd (contracts hd hf hp hy)
  rw [Expr.subst,Expr.sub_wk] at z
  have k := z.app v
  change Has g _ (.two .ident (Expr.subst 0 x (Expr.wk 0 (chosen p y))) x) at k
  rw [Expr.sub_wk] at k
  exact k

def canonical (d f x : Expr) :=
  let y := Expr.two .app f x
  Expr.pack (inverseImage d f y) x (.one .refl y)
def project (d f x : Expr) :=
  Expr.bind .lam (inverseImage d f (.two .app f x)) (.one .fst (.var 0))
def leftPath (d f p x : Expr) :=
  Expr.two .ap (project d f x)
    (.two .app (.one .snd (.two .app p (.two .app f x))) (canonical d f x))

/-- The endpoints reduce by β and first projection to inverse(f(x)) and x. -/
theorem leftLaw (hd : Has [] d (.univ i)) (hr : Has [] r (.univ j)) (hf : Has [] f (Expr.fn d r))
    (hp : Has [] p (invertible d r f)) :
    Has [d] (leftPath d f p (.var 0)) (.two .ident
      (.two .app (project d f (.var 0)) (chosen p (.two .app f (.var 0))))
      (.two .app (project d f (.var 0)) (canonical d f (.var 0)))) := by
  have a : Has [d] (.var 0) d := .var (by rw [lookup,Expr.constant_wk hd.scope])
  have b : Has [d,d] (.var 1) d :=
    .var (by simp only [lookup,Option.map_some,Expr.constant_wk hd.scope])
  have u := hf.closed.applyClosed a hr
  have v := hf.closed.applyClosed b hr
  have w := fiber_typed (g:=[d]) (y:=.two .app f (.var 0)) hd hr hf
    (by rw [Expr.wk,Expr.constant_wk hf.scope]; exact v)
  let t := inverseImage d f (.two .app f (.var 0))
  have c : Has [d] (canonical d f (.var 0)) t := by
    refine Has.pack w a ?_
    rw [Expr.subst,Expr.sub_wk,Expr.subst,Expr.constant_sub hf.scope]
    exact .refl u
  have q : Has [t,d] (.var 0) (Expr.wk 0 t) := .var rfl
  have l : Has [d] (project d f (.var 0)) (Expr.fn t d) := .lam w (.fst q)
  exact .ap l (.fst (contracts hd hf hp u)) c (fiberLaw hd hf hp u c)

end RSTT.TT
