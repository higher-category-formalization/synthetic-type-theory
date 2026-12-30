import FlatParameters.CubeFlat

/-! The complete family of antecedents of the cube detection rule for
a full embedding covering flat points. Dimensions are external naturals.
No detection rule is used to construct these object terms. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode Transpose
variable {Γ : Env} {a b f h e p : Expr}

def test (n : Nat) (a b f : Expr) := flatTest (cubes n a) (cubes n b) (act n a f)

def tests : Nat → Expr → Expr → Expr → Expr → Expr → Expr → Expr
| 0, a, b, f, _, e, p => flatEquiv 0 0 a b f e p
| n+1, a, b, f, h, e, p =>
    tests n a.power b.power (powMap a f) (fullPower a b f h)
      (uniquePower a b f e) (powerPoints b h p)

theorem sub_test (s : Sub) (n : Nat) (a b f : Expr) :
    sub s (test n a b f) = test n (sub s a) (sub s b) (sub s f) := by
  simp only [test,flatTest,sub_invertible,sub,sub_cubes,sub_act]

section
variable (ha : Judges (Γ.lock flat) a (.univ 0)) (hb : Judges (Γ.lock flat) b (.univ 0))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hh : Judges (Γ.lock flat) h (full a b f))
    (he : Judges (Γ.lock flat) e (embedding a b f)) (hp : Judges (Γ.lock flat) p (points a b f))
include ha hb hf

theorem testTyped (n : Nat) : Judges Γ (test n a b f) (.univ 0) :=
  flatTestTyped (cubesTyped n ha) (cubesTyped n hb) (actTyped n ha hf)

include hh he hp

theorem testsTyped (n : Nat) : Judges Γ (tests n a b f h e p) (test n a b f) := by
  induction n generalizing a b f h e p with
  | zero => exact flatEquivTyped ha hb hf he hp
  | succ n ih =>
    exact ih ha.power hb.power (powerAction ha hf)
      (fullPowerTyped ha hb hf hh) (uniquePowerTyped ha hb hf he)
      (powerPointsTyped ha.again hb.again hf.again hh hp)

end

/-- Axiom 6 as an explicit rule interface. R is the receiving theory's
type-inhabitation relation. This package provides no instance of this
rule for the smaller syntax without a detection primitive. -/
def Separates (R : Env → Expr → Prop) :=
  ∀ {Γ : Env} {a b f : Expr},
    Judges (Γ.lock flat) a (.univ 0) → Judges (Γ.lock flat) b (.univ 0) →
    Judges (Γ.lock flat) f (a.fn b) →
    (∀ n : Nat, ∃ t, Judges Γ t (test n a b f)) → R Γ (invertible a b f)

theorem detect {R : Env → Expr → Prop} (sep : Separates R)
    (ha : Judges (Γ.lock flat) a (.univ 0)) (hb : Judges (Γ.lock flat) b (.univ 0))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hh : Judges (Γ.lock flat) h (full a b f))
    (he : Judges (Γ.lock flat) e (embedding a b f)) (hp : Judges (Γ.lock flat) p (points a b f)) :
    R Γ (invertible a b f) :=
  sep ha hb hf (fun n => ⟨_, testsTyped ha hb hf hh he hp n⟩)

end RSTT.FlatParameters.Detection
