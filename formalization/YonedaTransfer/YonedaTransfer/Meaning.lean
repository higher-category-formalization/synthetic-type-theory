import YonedaTransfer.Local
import ReedyModel.Equivalence

/-! Identify the full internal equivalence predicate for any read
ordinary arrow, including its generic fiber over the target. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

namespace Meaning
variable {W : Double.{u}} {e : Open.Env (stage B) m W}
  {T D' : FamilyAt W} {Z : FamilyAt T.total}

theorem expand (h : WF B.cube B.faces) {s : (T.pi Z).Value}
    (r : Eval (@M.table) e f ((T.pi Z).elem s)) :
    Eval (@M.table) (e.extend T) f.expand (Z.elem (applyAt Z.name s)) := by
  have k := (termMode (@M.table)).shift h r T
  rw [Naturality.pi_elem] at k
  let g := T.projection
  let d := Split.lift T.d.p T.name g
  let v := fresh T.forget
  have i : Eval (@M.table) (e.extend T) (.var 0) ((T.pull g).elem v) := .var _ 0
  have p := Eval.app (T := T.pull g) (Z := Z.pull d)
    (s := Naturality.piPull T Z s g) k i
  rw [← Naturality.applyAt_pull,Tm.shift_eq] at p
  exact p

abbrev arr (T Y : FamilyAt W) := T.pi (Y.pull T.projection)
abbrev body (T Y : FamilyAt W) (s : (arr T Y).Value) :
    Sec Y.d.p (Y.name.comp (Fibers.left T.d.p T.name)) :=
  applyAt (Y.pull T.projection).name s

def fibers (T Y : FamilyAt W) (s : (arr T Y).Value) : FamilyAt Y.total :=
  ⟨.sigma T.tag (.identity Y.tag), Fibers.name (body T Y s)⟩

abbrev equiv (T Y : FamilyAt W) (s : (arr T Y).Value) :=
  Y.pi (Open.Relative.contr (fibers T Y s))

theorem names (h : WF B.cube B.faces)
    (a : Named (@M.table) e A T) (b : Named (@M.table) e D D')
    {s : (arr T D').Value} (r : Eval (@M.table) e f ((arr T D').elem s)) :
    Named (@M.table) e (A.isEquiv D f) (equiv T D' s) := by
  let R := T.pull D'.projection
  let U := D'.pull T.projection
  let g := D'.projection
  let v := Naturality.piPull T U s g
  have k := (termMode (@M.table)).shift h r D'
  rw [Tm.shift_eq] at k
  have p := expand (M := M) (T := R) (Z := U.pull (Split.lift T.d.p T.name g)) (s := v) h k
  unfold v at p
  rw [← Naturality.applyAt_pull] at p
  have i := (b.shift h D').shift h R
  have z := Named.path (T := (D'.pull D'.projection).pull R.projection) (s := (body T D' s).pull (Split.lift T.d.p T.name g))
    (r := (fresh D'.forget).pull R.projection) i p (Eval.var _ (Fin.succ 0))
  exact .pi b (Open.Relative.contr_name h (.sigma (a.shift h D') z))

theorem asSec (Y : FamilyAt W) (Z : FamilyAt Y.total) :
    (Y.pi (Open.Relative.contr Z)).Value =
      Sec (function Y.d.p (paths Z.d).predicate)
        (encode (p := Y.d.p) (a := Y.name) (Paths.code Z.d.p Z.name)).map := rfl

theorem criterion (T Y : FamilyAt W) (s : (arr T Y).Value) :
    Nonempty (equiv T Y s).Value ↔ Levelwise (Fibers.total (body T Y s)) :=
  by
    let d : Display admissible := ⟨_,_,sum T.d.p (paths Y.d).q,
      sum_fib T.d.ok (paths_valid Y.d).endpoints⟩
    have e := Fibers.equiv_iff (p := T.d.p) (q := Y.d.p) (a := T.name) (b := Y.name)
      (body T Y s) T.d.ok (paths_valid Y.d) (paths_valid d)
    unfold equiv
    rw [asSec]
    exact e

theorem weak (l : Legal (@M.table) Γ e)
    (t : HasType B Γ f (A.arrow D)) (d : IsType B Γ D)
    (a : Named (@M.table) e A T) (b : Named (@M.table) e D D')
    {s : (arr T D').Value} (r : Eval (@M.table) e f ((arr T D').elem s))
    (v : Real M B Γ (A.isEquiv D f)) : Levelwise (Fibers.total (body T D' s)) :=
  (criterion T D' s).mp (Real.atName v (t.isEquiv d) l (names (M := M) d.regular.ctx.wf a b r))

end Meaning

end
end RSTT.Simplicial.Split.External
