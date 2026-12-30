import FlatParameters.GlueLiftIdentity

/-! The two consequences of marked gluing on an arbitrary line. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow atEach familyMap glueAt)
open GlueLift (zeros result pullBack whole)
open Promotion.DiagramTest (P)
set_option maxRecDepth 25000
set_option maxHeartbeats 4200000

def lineData (i b m s : Form) (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (arrow i) fun f => k (arrow i) fun g => k (familyMap i f g) fun h =>
  k (arr i i) fun u => k (atEach i s f) fun sf => k (atEach i s g) fun sg =>
  k (result i b f g h (app m f) (app m g) (zeros i b u)) (body f g h u sf sg)

def lineLift (i b m s l : Form) := lineData i b m s all fun f g h u _ _ _ =>
  app l (glueAt i f g h (zeros i b u))
def projects (i m f g h q : Form) := all (whole i f g h q) fun v =>
  arr (two m (glueAt i f g h q) v) (two m g (pullBack i v))
def linePreserves (i b m s o : Form) := lineData i b m s all fun f g h u _ _ _ =>
  arr (app o (glueAt i f g h (zeros i b u))) (projects i m f g h (zeros i b u))

def liftRule := lineLift I lo P GluingHorn.simpleCode GlueLift.chosenLine
def preservesRule := linePreserves I lo P GluingHorn.simpleCode GlueLift.compares
end RSTT.FlatParameters.Derivation.MarkedRows
