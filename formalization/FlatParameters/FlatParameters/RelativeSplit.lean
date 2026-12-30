import FlatParameters.RelativeInd
import FlatParameters.TrianglePath

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Dependent elimination on the actual two nested Σ types.
The resulting β rule is packaged for use at the two faces. -/

def inCoordinates (a m d : Form) :=
  all a fun i => all a fun j => all (ord m j i) fun q =>
    app d (Horn.atPoint a m i j q)

def splitRule :=
  all (U 0) fun a => all (arr a (arr a a)) fun m =>
  let t := tri a m
  all (arr t (U 0)) fun d => all (inCoordinates a m d) fun k =>
  sum (Induction.sections t d) fun f =>
  all a fun i => all a fun j => all (ord m j i) fun q =>
    eq (app f (Horn.atPoint a m i j q)) (three k i j q)

section
open Script Sorting
def splitScript : Script :=
  Script.lam (Script.U 0) fun a => Script.lam (Sorting.op a) fun m =>
  let t := Sorting.triangle a m
  Script.lam (Script.arr t (Script.U 0)) fun d =>
  let fields := piT a fun i => piT a fun j => piT (Sorting.rel m i j) fun q =>
    Script.app d (Sorting.mk a m i j q)
  Script.lam fields fun k =>
    let atCoords := fun i j q => Script.app (Script.app (Script.app k i) j) q
    let result := sig (piT t (Script.app d)) fun f =>
      piT a fun i => piT a fun j => piT (Sorting.rel m i j) fun q =>
        path (Script.app f (Sorting.mk a m i j q)) (atCoords i j q)
    let g := Script.lam a fun i =>
      let b := Sorting.fiber a m i
      let inner := Script.lam b fun z => Script.app d (Script.pair t i z)
      Script.lam b fun z => Script.split z inner (Script.app k i)
    let f := Script.lam t fun z => Script.split z d g
    let p := Script.lam a fun i => Script.lam a fun j =>
      Script.lam (Sorting.rel m i j) fun q => Script.refl (atCoords i j q)
    Script.pair result f p
end

/-! In the β check the first projection contains a split. The
unannotated raw split omits its motive. Recover the target sort
from the annotated Σ family by ordinary substitution. -/

theorem substitute {Γ : Env} {a b x : Expr} {i : Nat}
    (hb : Every (Γ.bind a) b (.univ i)) (hx : Every Γ x a) :
    Every Γ (Expr.subst 0 x b) (.univ i) := by
  intro k Δ r
  rw [shift_subst]
  exact (hb (r.snoc _)).inst (hx r)

def pairStep (f : Engine) (s : Scope) (t : Code) : Answer s t :=
  match t with
  | .pack (.bind .sigma a b) x y => do
    let some ⟨_,ha⟩ := levelOf f s a | none
    let some ⟨_,hb⟩ := levelOf f (s.bind a.raw) b | none
    let some ⟨hx⟩ := check f s x a.raw | none
    let some ⟨v,hy⟩ := f s y | none
    let some ⟨q⟩ := conversion v (Expr.subst 0 x.raw b.raw) | none
    return ⟨_,.pack (.sigma ha hb) hx (hy.conv (substitute hb hx) q)⟩
  | u => step f s u

def pairSearch : Nat → Engine
| 0 => fun _ _ => none
| n+1 => pairStep (pairSearch n)

theorem splitChecked : Every .empty splitScript.read (splitRule 0) :=
  ((check (pairSearch 80) .empty (splitScript 0) (splitRule 0)).get
    (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.Relative
