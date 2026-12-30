import FlatParameters.MarkedPreserves

/-! A mixed product of propositions is a proposition. This is needed
when the name lives in U₁ but the preservation test lives in U₀. -/
namespace RSTT.FlatParameters.Derivation.MarkedNames
open TT Products
open Categories (names)
open GlueLift (Preserves)
open RelativeGluing (Map)
set_option maxRecDepth 32000
set_option maxHeartbeats 4900000
variable {Γ : Env} {n : Nat} {x a b f u v p : Expr}

namespace Product
open Script Sorting
open SubtypeTest (pairArg sub_pairArg)

def rule := piT (U 1) fun a => piT (U 0) fun b =>
  arr (isProp a) (arr (isProp b) (isProp (prod a b)))
def mixed := lam (U 1) fun a => lam (U 0) fun b =>
  lam (isProp a) fun l => lam (isProp b) fun r =>
    let t := prod a b
    lam t fun u => split u (lam t fun z => piT t (path z)) (lam a fun x => lam b fun y =>
      let p := pair t x y
      lam t fun v => split v (lam t (path p)) (lam a fun x' => lam b fun y' =>
        joinPath 1 t p (pair t x' y) (pair t x' y')
          (ap (lam a fun z => pair t z y) (bin l x x'))
          (ap (lam b fun z => pair t x' z) (bin r y y'))))

theorem checked : Every .empty mixed.read rule.read :=
  verified (t:=mixed) (a:=rule) 100 (by unfold derivable; decide +kernel)

def second (a : Expr) := Expr.bind .pi (.univ 0) (pairArg (a.wk 0) (.var 0))
theorem sub_second (s : Sub) (a : Expr) : sub s (second a) = second (sub s a) := by
  simp only [second,sub,sub_pairArg,sub_wk]; rfl

def combine (n : Nat) (a b u v : Expr) :=
  if n = 0 then evaluate (evaluate mixed.read a b) u v else SubtypeTest.pairProof a b u v

theorem combineTyped (hn : n ≤ 1) (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ n))
    (hu : Judges Γ u (Test.prop a)) (hv : Judges Γ v (Test.prop b)) :
    Judges Γ (combine n a b u v) (Test.prop (pairOf a b)) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · have k : Judges Γ mixed.read (.bind .pi (.univ 1) (second (.var 0))) :=
      RelativeGluing.specialize checked Γ
    have s := k.app ha
    rw [← sub_replace,sub_second] at s
    change Judges Γ _ (second a) at s
    have t := s.app hb
    rw [← sub_replace,sub_pairArg,sub_replace,Expr.sub_wk] at t
    exact (t.applyFn hu).applyFn hv
  · exact SubtypeTest.pairProofTyped ha hb hu hv

end Product

def unique (n : Nat) (x a b f : Expr) :=
  let k := Preserves x a b f
  let h := Product.combine n (names x b) k (FamilyPaths.unique n x b) (preserves n x a b f)
  SubtypeTest.pairProof (names x a) (pairOf (names x b) k) (FamilyPaths.unique n x a) h

variable (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b))
include hn hx ha hb hf

theorem uniqueTyped : Judges Γ (unique n x a b f) (Test.prop (data x a b f)) := by
  have d := FamilyPaths.namesAt hn hx hb
  have k := preservesSort hn hx ha hb hf
  have t := Product.combineTyped hn d k (FamilyPaths.uniqueTyped hn hx hb)
    (preservesTyped hn hx ha hb hf)
  have q := pairTyped d k
  rw [Nat.max_eq_left hn] at q
  exact SubtypeTest.pairProofTyped (FamilyPaths.namesAt hn hx ha) q
    (FamilyPaths.uniqueTyped hn hx ha) t

end RSTT.FlatParameters.Derivation.MarkedNames
