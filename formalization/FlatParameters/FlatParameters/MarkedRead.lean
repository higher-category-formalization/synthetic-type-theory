import FlatParameters.MarkedAssembly
import FlatParameters.MarkedLines
/-! Encode and recognize a marked edge by pulling the line along a
coordinate map and applying the matching criterion. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow familyMap atEach glueAt)
open GluingHorn (mapTo)
open GlueLift (whole pullBack mapType decoration)
set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

def param (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (U 0) fun t => k (arr t i) fun u =>
  k (arrow t) fun w => k (mapType i) fun m => k (predicate t) (body i b t u w m)
def rematch (t u w r f x : Form) :=
  app r (matched t w (mapTo t f u) (mapTo t x u))
def relabel (i t u w m r : Form) := all (arrow i) fun f => all (rows i f) fun x =>
  arr (two m f x) (rematch t u w r f x)
def recognize (i t u w m r : Form) := all (arrow i) fun f => all (rows i f) fun x =>
  arr (rematch t u w r f x) (two m f x)
end RSTT.FlatParameters.Derivation.MarkedRows
