import FlatParameters.Engine

/-! Binder notation for kernel-checked object terms. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev Script := Nat → Code
namespace Script
def free (i : Nat) : Script := fun n => .var (n-i-1)
def read (x : Script) := (x 0).raw
def U (i : Nat) : Script := fun _ => .univ i
def binder (o : Binder) (a : Script) (b : Script → Script) : Script :=
  fun n => .bind o (a n) (b (free n) (n+1))
def lam := binder .lam
def piT := binder .pi
def sig := binder .sigma
def arr (a b : Script) := piT a fun _ => b
def app (f x : Script) : Script := fun n => .two .app (f n) (x n)
def path (x y : Script) : Script := fun n => .two .ident (x n) (y n)
def asT (x a : Script) : Script := fun n => .asType (x n) (a n)
def refl (x : Script) : Script := fun n => .one .refl (x n)
def eta (x : Script) : Script := fun n => .one .eta (x n)
def fst (z : Script) : Script := fun n => .one .fst (z n)
def snd (z : Script) : Script := fun n => .one .snd (z n)
def pair (s x y : Script) : Script := fun n => .pack (s n) (x n) (y n)
def split (x m d : Script) : Script := fun n => .casesOnPair (x n) (m n) (d n)
def ap (f p : Script) : Script := fun n => .two .ap (f n) (p n)
def elim (i : Nat) (a x m d y p : Script) : Script :=
  app (app (app (app (fun n => .two (.ind i) (a n) (x n)) m) d) y) p
def ua (a b : Script) : Script := fun n => .two .ua (a n) (b n)
def idF (a : Script) := lam a id
def contr (a : Script) := sig a fun x => piT a fun y => path x y
def fiberT (a f y : Script) := sig a fun x => path (app f x) y
def eqv (a b f : Script) := piT b fun y => contr (fiberT a f y)
def equiv (a b : Script) := sig (arr a b) (eqv a b)
def projection (a p : Script) := lam (sig a (app p)) fst

def derivable (t a : Script) (fuel : Nat := 80) :=
  (check (search fuel) .empty (t 0) a.read).isSome

theorem verified {t a : Script} (fuel : Nat) (h : derivable t a fuel) :
    Every .empty t.read a.read := certified (g := .empty) (t := t 0) fuel h

end Script
end RSTT.FlatParameters.Derivation
