import FlatParameters.Transport35Square
import FlatParameters.HornSeparation

/-! The two triangles of a square over a line in the base. Their
horizontal and diagonal edges compute directly. The two remaining
edges require dependent function eta. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Faces
open Square
def atEdge (i j m d t : Form) := two m (slice i j d) (slice i j t)
def comparing (u v : Form) := Form.prod (arr u v) (arr v u)
def condition (i t p q r m x a : Form) :=
  all (arr t x) fun f =>
    let d := mapTo t a f
    all (rows t d) fun v =>
      arr (atEdge i p m d v) (comparing (atEdge i q m d v) (atEdge i r m d v))
def diagram (i x a u : Form) := lam i fun j => lam i fun k =>
  app a (pair (product x i) (app u j) k)
def needs (i b e m x a : Form) :=
  all (arr i x) fun u => Square.triangles i b e m (diagram i x a u)
def family (i b e t p q r m x a : Form) :=
  arr (condition i t p q r m (product x i) a) (needs i b e m x a)
def settings (n : Nat) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (arr i (arr i i)) fun l =>
  k (Horn.lowerBound i b l) fun s => k (Horn.upperBound i e l) fun w =>
  k (all i fun j => Horn.ord l j j) fun h => k (GlueLift.mapType i) fun m =>
  k (U n) fun x => k (arrow (product x i))
    (body i b e (Horn.tri i l) (Horn.lower i b l s) (Horn.upper i e l w) (Horn.thin i l h) m x)

def rule (n : Nat) := settings n all family
def expand (i m g v y : Form) :=
  let a := rows i g
  let f := lam i fun j => app v j
  carry 0 a (app m g) v y f (Disjunction.back 0 a f v (unary .eta v))

def proof (n : Nat) := settings n lam fun i b e t p q r m x a =>
  lam (condition i t p q r m (product x i) a) fun c =>
  lam (arr i x) fun u =>
    let d := diagram i x a u
    lam (grid i d) fun v =>
      let adjust := fun j z => expand i m (app d j) (app v j) z
      let lower := lam t fun z => pair (product x i) (app u (fst z)) (fst (snd z))
      let upper := lam t fun z => pair (product x i) (app u (fst (snd z))) (fst z)
      let down := lam t fun z => two v (fst z) (fst (snd z))
      let up := lam t fun z => two v (fst (snd z)) (fst z)
      let compose := lam (across i m d v b) fun j =>
        lam (verticalAt m d v e) fun k => app (fst (three c lower down j)) (adjust e k)
      let cancel := lam (verticalAt m d v b) fun j =>
        lam (long i m d v) fun k => app (snd (three c upper up (adjust b j))) k
      pair (Square.both i b e m d v) compose cancel


theorem checked0 : Every .empty (proof 0 0) (rule 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (proof 1 0) (rule 1 0) :=
  validate (by unfold accepts; decide +kernel)

end Faces
end RSTT.FlatParameters.Derivation.Transport35
