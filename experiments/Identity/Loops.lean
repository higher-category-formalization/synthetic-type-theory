import Foundation

/-!
A family with trivial action on loops and a family with conjugation action.
After specialization both terms have exactly the same result type.
-/
namespace IdentityProbe
open RSTT RSTT.Ordinary

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {A : Ty S n m} {a d q : Tm S n m}

def atEnd (a : Tm S n m) : Bool → Tm S n (m+1)
  | false => a.sub TSub.shift
  | true => .var 0

def loops (A : Ty S n m) (a : Tm S n m) (move : Bool) : Ty S n (m+2) :=
  (Ty.path (A.sub TSub.shift) (atEnd a move) (atEnd a move)).sub TSub.shift

theorem specialize (A : Ty S n m) (a q : Tm S n m) (move : Bool) :
    (loops A a move).atPath a q = .path A a a := by
  rw [loops, Ty.atPath, Ty.sub_comp _ TSub.shift, TSub.shift_lift, ← Ty.sub_comp, Ty.drop_inst]
  cases move <;> simp only [atEnd, Ty.sub, Ty.drop_inst, Tm.sub, Tm.sub_comp]
  · change Ty.path A (a.sub Tm.var) (a.sub Tm.var) = _
    rw [Tm.sub_id]
  · rfl

def family (x : HasType B Γ a A) (move : Bool) :
    IsType B Γ (A.jType a (loops A a move)) := by
  let r := x.regular
  let w := Derivation.snoc r.ctx r.out
  have z : HasType B (Γ.snoc A) (atEnd a move) (A.sub TSub.shift) := by
    cases move
    · exact x.weaken w
    · exact .var w 0
  let h := Derivation.pathF (r.out.weaken w) (x.weaken w) (.var w 0)
  exact .piF r.out (.piF h ((Derivation.pathF (r.out.weaken w) z z).weaken (.snoc w h)))

def probe (A : Ty S n m) (a d q : Tm S n m) (move : Bool) : Tm S n m :=
  .app (.app (.j (A.jType a (loops A a move)) d) a) q

def sameConclusion (x : HasType B Γ a A) (b : HasType B Γ d (.path A a a))
    (p : HasType B Γ q (.path A a a)) (move : Bool) :
    HasType B Γ (probe A a d q move) (.path A a a) := by
  have u := Derivation.idElim (d := d) (family x move) x (by rw [specialize]; exact b)
  have v := u.applyJ x p
  rw [specialize] at v
  exact v

def compute (x : HasType B Γ a A) (b : HasType B Γ d (.path A a a)) (move : Bool) :
    TmEq B Γ (probe A a d (.refl a) move) d (.path A a a) := by
  have u := Derivation.jBeta (d := d) (family x move) x (by rw [specialize]; exact b)
  rw [specialize] at u
  exact u

#print axioms sameConclusion
#print axioms compute
#print axioms Derivation.natural
#print axioms Derivation.regular
#print axioms Derivation.reindex

end IdentityProbe
