import Foundation.Semantics.Descent.Rigid

/-!
# Locating the exceptional spine

A typed elimination either has a unique intermediate type, contains
a beta redex on its spine, or reaches a Figure 3 constructor.
No normalization theorem is used.
-/
namespace RSTT.Descent
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m}

inductive Obstacle where
  | compute
  | split
  | empty

/-- The spine follows the function of each application and the subject
of each projection or shape evaluation. -/
inductive Spine (B : Base T n) : Obstacle → Tm S n m → Prop where
  | pi : Spine B .compute (.app (.lam b) a)
  | fstPair : Spine B .compute (.fst (.pair a b))
  | sndPair : Spine B .compute (.snd (.pair a b))
  | ext : Spine B .compute (.eval (.extLam ψ b) s)
  | abort : Holds B .bot → Spine B .empty .abort
  | glue : Holds B (.disj p q) → Spine B .split (.glue p q a b)
  | app : Spine B k f → Spine B k (.app f a)
  | fst : Spine B k a → Spine B k (.fst a)
  | snd : Spine B k a → Spine B k (.snd a)
  | eval : Spine B k f → Spine B k (.eval f s)

theorem Spine.empty {a : Tm S n m} (e : Spine B .empty a) : Nonempty (Holds B .bot) := by
  generalize h : Obstacle.empty = k at e
  induction e <;> cases h <;> first | exact ⟨by assumption⟩ | apply_assumption <;> rfl

inductive Status (B : Base T n) : Tm S n m → Ty S n m → Prop where
  | rigid : Rigid a → Status B a A
  | blocked : Spine B k a → Status B a A
  | refl : Status B (.refl a) (.path A x y)
  | lam : Status B (.lam b) (.pi A P)
  | pair : Status B (.pair a b) (.sigma A P)
  | ext {I : Cube S} {φ ψ : Shape I} {a b A : _} : Status B (.extLam ψ b) (.ext φ ψ A a)

namespace Status
variable {a b : Tm S n m} {A C : Ty S n m}
theorem change (r : Status B a A) (e : TyEq B Γ A C) : Status B a C := by
  cases r with
  | rigid r => exact .rigid r
  | blocked s => exact .blocked s
  | refl => cases invert e; exact .refl
  | lam => cases invert e; exact .lam
  | pair => cases invert e; exact .pair
  | ext => cases invert e; exact .ext

theorem analyze {a : Tm S n m} {A : Ty S n m} (x : HasType B Γ a A) : Status B a A :=
  match x with
  | .conv x e => (analyze x).change e
  | .var _ _ => .rigid (.var _)
  | .unit _ => .rigid .unit
  | .idElim .. => .rigid (.j _ _)
  | .introId .. => .refl
  | .lam .. => .lam
  | .pair .. => .pair
  | .extIntro .. => .ext
  | .abort u _ => .blocked (.abort u)
  | .glue u .. => .blocked (.glue u)
  | .app f _ => by
    cases analyze f with
    | rigid r => exact .rigid (.app r)
    | blocked s => exact .blocked (.app s)
    | lam => exact .blocked .pi
  | .fst w => by
    cases analyze w with
    | rigid r => exact .rigid (.fst r)
    | blocked s => exact .blocked (.fst s)
    | pair => exact .blocked .fstPair
  | .snd w => by
    cases analyze w with
    | rigid r => exact .rigid (.snd r)
    | blocked s => exact .blocked (.snd s)
    | pair => exact .blocked .sndPair
  | .evalAt f _ _ _ => by
    cases analyze f with
    | rigid r => exact .rigid (.eval r)
    | blocked s => exact .blocked (.eval s)
    | ext => exact .blocked .ext

/-- Every problematic eliminator has a redex, a cover, or a contradiction
on its spine. No hypothesis on normalization of the argument is needed. -/
theorem app {P : Ty S n (m+1)} (x : HasType B Γ a (.pi A P)) (y : HasType B Γ a C)
    (e : ¬ Nonempty (TyEq B Γ (.pi A P) C)) (b : Tm S n m) :
    ∃ k, Spine B k (.app a b) := by
  cases analyze x with
  | rigid r => exact (e (r.unique x y)).elim
  | blocked s => exact ⟨_,.app s⟩
  | lam => exact ⟨_,.pi⟩

theorem projections {P : Ty S n (m+1)}
    (x : HasType B Γ a (.sigma A P)) (y : HasType B Γ a C)
    (e : ¬ Nonempty (TyEq B Γ (.sigma A P) C)) :
    ∃ k, Spine B k (.fst a) ∧ Spine B k (.snd a) := by
  cases analyze x with
  | rigid r => exact (e (r.unique x y)).elim
  | blocked s => exact ⟨_,.fst s,.snd s⟩
  | pair => exact ⟨_,.fstPair,.sndPair⟩

theorem evaluation {I : Cube S} {φ ψ : Shape I} {P : Ty S (n+1) m} {u : Tm S (n+1) m}
    (x : HasType B Γ a (.ext φ ψ P u)) (y : HasType B Γ a C)
    (e : ¬ Nonempty (TyEq B Γ (.ext φ ψ P u) C)) (s : Point S n) :
    ∃ k, Spine B k (.eval a s) := by
  cases analyze x with
  | rigid r => exact (e (r.unique x y)).elim
  | blocked t => exact ⟨_,.eval t⟩
  | ext => exact ⟨_,.ext⟩

end Status
end RSTT.Descent
