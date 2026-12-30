import YonedaTransfer
import ReedyModel.Parameter.Spine

/-! The boundary in the read outgoing hom is the actual pair of endpoints. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 124000
set_option maxRecDepth 4096

namespace Lines
open Pasting

def left : Shape.Inclusion theory lo boundary₁ := ⟨.inl (.hyp .here lo.form) hi.form⟩
def right : Shape.Inclusion theory hi boundary₁ := ⟨.inr lo.form (.hyp .here hi.form)⟩

theorem readVar {L : Open.Profile} {M : Open.Model.{u} L} {n m}
    {B : Open.Stage n} {W : Double.{u}} {e : Open.Env B m W} {i z}
    (r : Eval (@M.table) e (.var i) z) : z = e.vars i := by
  cases r
  rfl

variable (I : Input.{u}) (a : Hom terminal I.X)
abbrev T := I.baseTy terminal
abbrev objAt := (fresh (T I).forget).map
abbrev fixed := a.comp (T I).projection
abbrev family := ((T I).pull (T I).projection).pull (fst (T I).total Line)

def bdy : ((family I).pull (Families.base _ endsIn)).Value :=
  ⟨Pasting.ends (fixed I a) (objAt I),rfl⟩

def arrows := Tagged.Ty.extension endIn (family I) (bdy I a)

variable (h : IsReedyLeftFibration (map I.p))
abbrev env := (I.atPoint h a).extend (T I)
abbrev guard := Segal.ends (Tm.var 1) (.var 0) (.var 0) (n := 1) (m := 3)

theorem proj {V : Double.{u}} {k : Tagged.Tag.{u}} {s t : Hom V k.display.E}
    (e : Tagged.Elem.mk k s = Tagged.Elem.mk k t) : s = t :=
  eq_of_heq (Tagged.Elem.mk.inj e).2

theorem readEnds (b : ((family I).pull (Families.base _ endsIn)).Value)
    (v : Eval (@I.model.table) ((env I a h).over boundary₁) guard
      (((family I).pull (Families.base _ endsIn)).elem b)) : b = bdy I a := by
  have l := readVar (M := I.model) (Glue.betaL (genericMember WF.nil lo) (Ext.restrict WF.nil left v))
  have r := readVar (M := I.model) (Glue.betaR (genericMember WF.nil hi) (Ext.restrict WF.nil right v))
  let e := (env I a h)
  let z := point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩
  let o := point (D := hi) e.pts typedOne ⟨WF.nil,.refl typedOne⟩
  have k : b.map.comp (pin _ low) = fixed I a :=
    proj (k := (T I).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) z)) l)
  have j : b.map.comp (pin _ high) = objAt I :=
    proj (k := (T I).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) o)) r)
  apply Sec.ext
  apply endsCover.ext
  · exact Hom.ext fun x => (Hom.at k x.1).trans (Hom.at (ends_low _ _) x.1).symm
  · exact Hom.ext fun x => (Hom.at j x.1).trans (Hom.at (ends_high _ _) x.1).symm

abbrev ca := shiftA.sub TSub.shift
abbrev cp := shiftP.sub (TSub.lift TSub.shift)
abbrev out := outgoing ca (.var 0)

theorem aName : Named (@I.model.table) (I.atPoint h a) ca (T I) :=
  I.baseName _ _ _ WF.nil

theorem withBoundary {L : Open.Profile} (M : Open.Model.{u} L) {n m : Nat}
    {B : Base (language L) n} {Γ : Ctx sig n m} {W : Double.{u}} {e : Open.Env (stage B) m W}
    {Y : Ty sig (n+1) m} {z : Tm sig (n+1) m} {Z : FamilyAt (prod W Line)}
    {b : (Z.pull (Families.base W endsIn)).Value} (l : Legal (@M.table) Γ e)
    (d : IsType B Γ (.ext boundary₁ line Y z)) (v : Named (@M.table) (e.over line) Y Z)
    (k : ∀ b', Eval (@M.table) (e.over boundary₁) z
      ((Z.pull (Families.base W endsIn)).elem b') → b' = b) :
    Named (@M.table) e (.ext boundary₁ line Y z) (Tagged.Ty.extension endIn Z b) := by
  have w := d.regular.ctx.wf
  have p := d.openExt.boundary
  obtain ⟨y,q⟩ := Reads.atName ((M.result p).2 (l.over w boundary₁))
    p.regular.ctx.wf p.regular.out (Ext.restrictName w endIn Z v)
  have u := k y q
  cases u
  exact .ext endIn v q

theorem outName : Named (@I.model.table) (env I a h) out (arrows I a) := by
  let d : IsType ground Input.pointed ca := Input.v.regular.out
  have p : IsType ground (Input.pointed.snoc ca) out := homForm (Input.v.wk d) d.newest
  have l := (I.atPointLegal h a).snoc WF.nil (aName I a h)
  have u := (aName I a h).shift WF.nil (T I)
  exact withBoundary I.model (Z := family I) (b := bdy I a) (z := guard)
    (Y := (ca.sub TSub.shift).ps .weaken) l p
    (FreeSegal.Transport.enter I.model WF.nil u (F := line)) (readEnds I a h)

end Lines

end
end RSTT.Simplicial.Split.External
