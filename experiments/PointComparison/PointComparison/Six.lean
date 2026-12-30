import PointComparison.Overlap

/-!
# RS 5.21, p. 30

The six arguments factor into two choices for the first coordinate
and three choices for the tail. Check every overlap uniformly. Horn
membership for an individual branch is a separate obligation.
-/
namespace RSTT.Ordinary.Six
open Simplicial

variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}

inductive Head (B : Base theory n) (i r : Point sig n) : Point sig n → Type
  | first : Holds B (le r i) → Head B i r i
  | second : Holds B (le i r) → Head B i r r

inductive Tail (B : Base theory n) (j k s : Point sig n) : Point sig n → Point sig n → Type
  | high : Holds B (le j s) → Tail B j k s j k
  | middle : Holds B (le k s) → Holds B (le s j) → Tail B j k s s k
  | low : Holds B (le s k) → Tail B j k s s s

variable {i j k r s x y z u v w : Point sig n}

def Head.agree (a : Head B i r x) (b : Head B i r u) : Deriv theory B.cube B.faces (.eq x u) := by
  cases a with
  | first ri =>
    cases b with
    | first => exact .refl (leSides ri.proof.form).2
    | second ir => exact leAntisymm ir.proof ri.proof
  | second ir =>
    cases b with
    | first ri => exact leAntisymm ri.proof ir.proof
    | second => exact .refl (leSides ir.proof.form).2

def Tail.agree (a : Tail B j k s y z) (b : Tail B j k s v w) (kj : Holds B (le k j)) :
    Deriv theory B.cube B.faces (.eq y v) × Deriv theory B.cube B.faces (.eq z w) := by
  have hj := (leSides kj.proof.form).2
  have hk := (leSides kj.proof.form).1
  cases a with
  | high js =>
    cases b with
    | high => exact ⟨.refl hj, .refl hk⟩
    | middle _ sj => exact ⟨leAntisymm js.proof sj.proof, .refl hk⟩
    | low sk => exact ⟨leAntisymm js.proof (leTrans sk.proof kj.proof),
        leAntisymm (leTrans kj.proof js.proof) sk.proof⟩
  | middle ks sj =>
    have hs := (leSides sj.proof.form).1
    cases b with
    | high js => exact ⟨leAntisymm sj.proof js.proof, .refl hk⟩
    | middle => exact ⟨.refl hs, .refl hk⟩
    | low sk => exact ⟨.refl hs, leAntisymm ks.proof sk.proof⟩
  | low sk =>
    have hs := (leSides sk.proof.form).1
    cases b with
    | high js => exact ⟨leAntisymm (leTrans sk.proof kj.proof) js.proof,
        leAntisymm sk.proof (leTrans kj.proof js.proof)⟩
    | middle ks _ => exact ⟨.refl hs, leAntisymm sk.proof ks.proof⟩
    | low => exact ⟨.refl hs, .refl hs⟩

abbrev triple (x y z : Point sig n) : Point sig n := .pair (.pair x y) z

/-- All six branches land in Δ³. The upper bound on s from Δ² is unnecessary. -/
def lands (a : Head B i r x) (b : Tail B j k s y z)
    (kj : Holds B (le k j)) (ji : Holds B (le j i)) :
    Holds B ((simplex 3).atPoint (triple x y z)) := by
  have jx : Deriv theory B.cube B.faces (le j x) := by
    cases a with
    | first => exact ji.proof
    | second ir => exact leTrans ji.proof ir.proof
  have h : Deriv theory B.cube B.faces (le z y) × Deriv theory B.cube B.faces (le y x) := by
    cases b with
    | high => exact ⟨kj.proof, jx⟩
    | middle ks sj => exact ⟨ks.proof, leTrans sj.proof jx⟩
    | low sk => exact ⟨leRefl (leSides sk.proof.form).1, leTrans sk.proof (leTrans kj.proof jx)⟩
  have hx := (leSides h.2.form).2
  have hy := (leSides h.2.form).1
  have hz := (leSides h.1.form).1
  have t := Typed.pair (Typed.pair hx hy) hz
  let ex : Deriv theory B.cube B.faces (.eq (triple x y z).fst.fst x) :=
    .trans (.fstCongr t.fst (.betaFst (.pair hx hy) hz)) (.betaFst hx hy)
  let ey : Deriv theory B.cube B.faces (.eq (triple x y z).fst.snd y) :=
    .trans (.sndCongr t.fst (.betaFst (.pair hx hy) hz)) (.betaSnd hx hy)
  exact ⟨kj.context, .conj (.relCongr (S := sig) () (.symm (.betaSnd (.pair hx hy) hz)) ey.symm h.1)
    (.relCongr (S := sig) () ey.symm ex.symm h.2)⟩

/-- This applies to g on Δ³ and h on a horn alike. Given membership on
the left, Figure 2 transports it to the right. The final step uses C. -/
def agreement {φ ψ : Shape (power 3)} {g : Tm sig n m} {F : Ty sig (n+1) m}
    {t : Tm sig (n+1) m} (d : HasType B Γ g (.ext φ ψ F t))
    (a : Head B i r x) (b : Tail B j k s y z) (a' : Head B i r u) (b' : Tail B j k s v w)
    (kj : Holds B (le k j)) (p : Holds B (ψ.atPoint (triple x y z))) :
    TmEq B Γ (.eval g (triple x y z)) (.eval g (triple u v w)) (F.ps (.single (triple x y z))) := by
  let ex := a.agree a'
  let eyz := b.agree b' kj
  have hx : Typed B.cube x interval := by
    cases a with
    | first ri => exact (leSides ri.proof.form).2
    | second ir => exact (leSides ir.proof.form).2
  have pair : Typed B.cube y interval ∧ Typed B.cube z interval := by
    cases b with
    | high => exact ⟨(leSides kj.proof.form).2, (leSides kj.proof.form).1⟩
    | middle ks _ => exact ⟨(leSides ks.proof.form).2, (leSides ks.proof.form).1⟩
    | low sk => exact ⟨(leSides sk.proof.form).1, (leSides sk.proof.form).1⟩
  let e := Deriv.pairCongr (.pair hx pair.1) pair.2 (.pairCongr hx pair.1 ex eyz.1) eyz.2
  have ht : Typed B.cube (triple x y z) (power 3) := .pair (.pair hx pair.1) pair.2
  have q := Deriv.transport (τ := fun _ => triple u v w) ψ.form (.singleton ht) (fun _ => e) p.proof
  exact localEval d ht (e.rightTyped ht) p ⟨p.context, q⟩ ⟨p.context, e⟩

end RSTT.Ordinary.Six
