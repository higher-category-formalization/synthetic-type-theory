import YonedaGeometry.Probe

/-! Evaluate a pair of dependent arguments in the probe comparison. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

namespace Probe
variable {L : Open.Profile} {t : Table.{u} L} {n m : Nat} {B : Open.Stage n}
  {W V : Double.{u}} {e : Open.Env B m W} {f x y : Tm sig n m}

theorem call (T : FamilyAt V) (Z : FamilyAt T.total) (g : Hom W V)
    (s : ((T.pi Z).pull g).Value) (v : (T.pull g).Value)
    (j : Eval (@t) e f (((T.pi Z).pull g).elem s))
    (r : Eval (@t) e x ((T.pull g).elem v)) :
    Eval (@t) e (f.app x) ((Z.pull (Sec.extend g v)).elem
      ((unpack T Z g s).pull (graph v))) :=
  Eval.app (T := T.pull g) (Z := Z.pull (up T g))
    (s := ⟨s.map,s.lies.trans (Split.name_pull Z.name g).symm⟩) j r

variable (A : FamilyAt terminal.{u}) (C : FamilyAt A.total) (D : FamilyAt C.total)

abbrev arg (a : A.Value) (W : Double.{u}) : (A.pull (Split.forget W)).Value :=
  a.pull (Split.forget W)

abbrev atArg (a : A.Value) := graph a

abbrev point (a : A.Value) (c : (C.pull (graph a)).Value) : Hom terminal C.total :=
  Sec.extend (graph a) c

abbrev pin (a : A.Value) (c : (C.pull (graph a)).Value) (W : Double.{u}) :=
  Families.pair (.id W) ((point A C a c).comp (Split.forget W))

theorem twiceAt (a : A.Value) (c : (C.pull (graph a)).Value)
    (b : Hom W (A.pi (C.pi D)).total)
    (j : Eval (@t) e f (((A.pi (C.pi D)).pull (Split.forget W)).elem
      (points _ W b)))
    (v : Eval (@t) e x ((A.pull (Split.forget W)).elem (arg A a W)))
    (w : Eval (@t) e y ((C.pull ((graph a).comp (Split.forget W))).elem (c.pull (Split.forget W)))) :
    Eval (@t) e ((f.app x).app y)
      ((D.pull ((point A C a c).comp (Split.forget W))).elem
        ((sections A C D W b).pull (pin A C a c W))) := by
  let g := Split.forget W
  let z := unpack A (C.pi D) g (points _ W b)
  let l := graph (arg A a W)
  let d := up A g
  have r := call A (C.pi D) g (points _ W b) (arg A a W) j v
  have k := call C D (d.comp l) (z.pull l) (c.pull g) r w
  rw [natural C D d z l] at k
  exact k

end Probe

end
end RSTT.Simplicial.Split.External
