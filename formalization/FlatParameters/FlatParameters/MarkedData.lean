import FlatParameters.NamesCut
import FlatParameters.Glue36ClassifiedAssignment

/-! Names of the two families and the preservation test for a fixed
family map. The base may be small. -/
namespace RSTT.FlatParameters.Derivation.MarkedNames
open TT Products
open Categories (names)
open GlueLift (Preserves)
open RelativeGluing (Map)
set_option maxRecDepth 32000
set_option maxHeartbeats 4900000
variable {Γ : Env} {n : Nat} {x a b f u v p : Expr}

def data (x a b f : Expr) :=
  pairOf (names x a) (pairOf (names x b) (Preserves x a b f))

def pack (x a b f u v p : Expr) :=
  Cocart.put (names x a) (pairOf (names x b) (Preserves x a b f)) u
    (Cocart.put (names x b) (Preserves x a b f) v p)

theorem sub_data (s : Sub) (x a b f : Expr) :
    sub s (data x a b f) = data (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [data,sub_pairOf,SmallNames.sub_names,Glue36.Applied.subPreserves]

def scope (n : Nat) :=
  ((((Env.empty.bind (.univ n)).bind ((Expr.var 0).fn (.univ 0))).bind
    ((Expr.var 1).fn (.univ 0))).bind (Map (.var 2) (.var 1) (.var 0)))

namespace Open
open TT.Form
open GlueLift (mapType markMap)
open Promotion.DiagramTest (P pTyped)
open Transpose (add)
def parameters (n : Nat) :=
  ([Map (.var 2) (.var 1) (.var 0), (Expr.var 1).fn (.univ 0), (Expr.var 0).fn (.univ 0),
    U n 2, mapType (free 0) 1, U 0 0] : List Expr).foldr (fun y u => Scope.bind u y) Scope.empty
def body := markMap (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) 6
def args : Sub :=
  let r := add (add (fun _ => .univ 0) (I 0)) (P 0)
  add (add (add (add r (.var 3)) (.var 2)) (.var 1)) (.var 0)
theorem bodySort (hn : n ≤ 1) : Every (parameters n).env body (.univ n) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl <;>
    exact MarkedRows.Variables.checkOpen (by unfold MarkedRows.Variables.valid; decide +kernel)

theorem assign (n : Nat) : SubOK (parameters n).env (scope n) args := by
  unfold parameters args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by rw [RelativeGluing.sub_Map]; exact .here)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (Judges.here (a:=(Expr.var 1).fn (.univ 0))).wk _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ((Judges.here (a:=(Expr.var 0).fn (.univ 0))).wk _).wk _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (((Judges.here (a:=.univ n)).wk _).wk _).wk _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact pTyped _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro k t ρ h
  cases h.1

end Open

theorem openSort (hn : n ≤ 1) :
    Judges (scope n) GlueLift.preservesBody (.univ n) := by
  have k := MarkedRows.fromOpen (σ:=Open.parameters n) (Open.assign n) (Open.bodySort hn)
  rw [show sub Open.args Open.body = GlueLift.preservesBody by decide +kernel] at k
  exact k

variable (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b))
include hn hx ha hb hf

theorem preservesSort : Judges Γ (Preserves x a b f) (.univ n) := by
  rw [Preserves,MarkedRows.substituteGraph _ _ _ _ GlueLift.preservesBody (by decide +kernel)]
  refine (openSort hn).replace ?_
  unfold scope MarkedRows.fourArgs
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by rw [RelativeGluing.sub_Map]; exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hb)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ha)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
  intro k t ρ h
  cases h.1

theorem dataTyped : Judges Γ (data x a b f) (.univ 1) := by
  have d := pairTyped (FamilyPaths.namesAt hn hx ha)
    (pairTyped (FamilyPaths.namesAt hn hx hb) (preservesSort hn hx ha hb hf))
  rw [Nat.max_eq_left hn] at d
  exact d

theorem packTyped (hu : Judges Γ u (names x a)) (hv : Judges Γ v (names x b))
    (hp : Judges Γ p (Preserves x a b f)) :
    Judges Γ (pack x a b f u v p) (data x a b f) := by
  have d := FamilyPaths.namesAt hn hx hb
  have k := preservesSort hn hx ha hb hf
  exact Cocart.putTyped (FamilyPaths.namesAt hn hx ha) (pairTyped d k) hu
    (Cocart.putTyped d k hv hp)

end RSTT.FlatParameters.Derivation.MarkedNames
