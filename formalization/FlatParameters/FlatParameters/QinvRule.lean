import FlatParameters.Happly
import FlatParameters.QuasiInverse
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def triangles (a g f : Script) := piT a fun x => path (app g (app f x)) x

def qinvType (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  piT (arr a b) fun f => piT (arr b a) fun g =>
  arr (triangles a g f) (arr (triangles b f g) (eqv a b f))

def qinvRule (i : Nat) := lam (U i) fun a => lam (U i) fun b =>
  lam (arr a b) fun f => lam (arr b a) fun g =>
  lam (triangles a g f) fun l => lam (triangles b f g) fun r =>
    fun k => embed (QuasiInverse.isEquiv i i (a k).raw (b k).raw
      (f k).raw (g k).raw (l k).raw (r k).raw)

theorem qinv (Γ : Env) (i : Nat) :
    Judges Γ (qinvRule i).read (qinvType i).read := by
  simp only [qinvRule,Script.read,Script.lam,Script.binder,Code.raw,raw_embed]
  exact .lam (.typeU _) (.lam (.typeU _)
    (.lam (Judges.fn (i:=i) (j:=i) (a:=.var 1) (b:=.var 0) (Judges.here.wk _) .here)
    (.lam (Judges.fn (i:=i) (j:=i) (a:=.var 1) (b:=.var 2) (Judges.here.wk _) ((Judges.here.wk _).wk _))
    (.lam (homotopyIdTyped (i := i) (a := .var 3) (b := .var 2) (g := .var 0) (f := .var 1) (((Judges.here.wk _).wk _).wk _) .here (Judges.here.wk _))
    (.lam (homotopyIdTyped (i := i) (a := .var 3) (b := .var 4) (g := .var 2) (f := .var 1) (((Judges.here.wk _).wk _).wk _)
      ((Judges.here.wk _).wk _) (Judges.here.wk _))
    (QuasiInverse.isEquivTyped (i := i) (j := i) (a := .var 5) (b := .var 4)
      (f := .var 3) (g := .var 2) (l := .var 1) (r := .var 0)
      (((((Judges.here.wk _).wk _).wk _).wk _).wk _)
      ((((Judges.here.wk _).wk _).wk _).wk _)
      (((Judges.here.wk _).wk _).wk _) ((Judges.here.wk _).wk _)
      (Judges.here.wk _) .here))))))

end RSTT.FlatParameters.Derivation
