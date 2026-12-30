import Foundation.RSTT.Ordinary.Derived.Maps

/-!
# Based path induction

All paths live in the object theory. A motive in the telescope
`y : A, p : Id A a y` is recorded in the Π-type decorating the eliminator.
The full path eliminator is its application to the endpoint and the path.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

theorem Tm.drop_inst (x a : Tm S n m) : (x.sub TSub.shift).sub (TSub.one a) = x := by
  rw [Tm.sub_comp]
  exact x.sub_id

theorem Ty.shift_sub (A : Ty S n m) (σ : TSub S n m l) :
    (A.sub TSub.shift).sub (TSub.lift σ) = (A.sub σ).sub TSub.shift := by
  rw [sub_comp, sub_comp, TSub.shift_lift]

def Ty.fromPoint (A : Ty S n m) (a : Tm S n m) : Ty S n (m+1) :=
  .path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0)

theorem Ty.fromPoint_inst (A : Ty S n m) (a b : Tm S n m) :
    (A.fromPoint a).sub (TSub.one b) = .path A a b := by
  rw [fromPoint, sub, Ty.drop_inst, Tm.drop_inst]
  rfl

theorem Ty.fromPoint_sub (A : Ty S n m) (a : Tm S n m) (σ : TSub S n m l) :
    (A.fromPoint a).sub (TSub.lift σ) = (A.sub σ).fromPoint (a.sub σ) := by
  rw [fromPoint, sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem Ty.atPath_drop (P : Ty S n (m+1)) (b q : Tm S n m) :
    (P.sub TSub.shift).atPath b q = P.sub (TSub.one b) := by
  rw [atPath, shift_sub, drop_inst]

def Tm.inductPath (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) (d b p : Tm S n m) :
    Tm S n m := .app (.app (.j (A.jType a C) d) b) p

theorem Tm.inductPath_sub (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2))
    (d b p : Tm S n m) (σ : TSub S n m l) :
    (inductPath A a C d b p).sub σ =
    inductPath (A.sub σ) (a.sub σ) (C.sub (TSub.lift (TSub.lift σ)))
      (d.sub σ) (b.sub σ) (p.sub σ) := by
  simp only [inductPath, sub, Ty.jType_sub]

namespace Derivation

def extend (h : IsType B Γ A) : WFContext B (Γ.snoc A) := .snoc h.regular.ctx h

def newest (h : IsType B Γ A) : HasType B (Γ.snoc A) (.var 0) (A.sub TSub.shift) :=
  .var h.extend 0

def wk {z : Judgment S n m} (t : Derivation B Γ z) (h : IsType B Γ A) :
    Derivation B (Γ.snoc A) (z.sub TSub.shift) := t.weaken h.extend

def fromPoint (x : HasType B Γ a A) : IsType B (Γ.snoc A) (A.fromPoint a) :=
  let h := x.regular.out
  .pathF (h.wk h) (x.wk h) h.newest

def jType (x : HasType B Γ a A) (M : IsType B ((Γ.snoc A).snoc (A.fromPoint a)) C) :
    IsType B Γ (A.jType a C) :=
  .piF x.regular.out (.piF x.fromPoint M)

def inductPath (M : IsType B ((Γ.snoc A).snoc (A.fromPoint a)) C)
    (base : HasType B Γ d (C.atPath a (.refl a))) (e : HasType B Γ p (.path A a b)) :
    HasType B Γ (.inductPath A a C d b p) (C.atPath b p) :=
  let ends := e.regular.out.openPath.2
  (Derivation.idElim (ends.1.jType M) ends.1 base).applyJ ends.2 e

def inductPathBeta (M : IsType B ((Γ.snoc A).snoc (A.fromPoint a)) C)
    (x : HasType B Γ a A) (base : HasType B Γ d (C.atPath a (.refl a))) :
    TmEq B Γ (.inductPath A a C d a (.refl a)) d (C.atPath a (.refl a)) :=
  .jBeta (x.jType M) x base

end Derivation

def Tm.transport (A : Ty S n m) (P : Ty S n (m+1)) (a b p d : Tm S n m) : Tm S n m :=
  .inductPath A a (P.sub TSub.shift) d b p

theorem Tm.transport_sub (A : Ty S n m) (P : Ty S n (m+1)) (a b p d : Tm S n m)
    (σ : TSub S n m l) :
    (transport A P a b p d).sub σ = transport (A.sub σ) (P.sub (TSub.lift σ))
      (a.sub σ) (b.sub σ) (p.sub σ) (d.sub σ) := by
  rw [transport, inductPath_sub, Ty.shift_sub]
  rfl

def Derivation.transport (h : IsType B (Γ.snoc A) P) (e : HasType B Γ p (.path A a b))
    (u : HasType B Γ d (P.sub (TSub.one a))) :
    HasType B Γ (.transport A P a b p d) (P.sub (TSub.one b)) := by
  let x := e.regular.out.openPath.2.1
  rw [← Ty.atPath_drop _ _ p]
  exact (h.wk x.fromPoint).inductPath (by rw [Ty.atPath_drop]; exact u) e

def Derivation.transportBeta (h : IsType B (Γ.snoc A) P) (x : HasType B Γ a A)
    (u : HasType B Γ d (P.sub (TSub.one a))) :
    TmEq B Γ (.transport A P a a (.refl a) d) d (P.sub (TSub.one a)) := by
  rw [← Ty.atPath_drop _ _ (.refl a)]
  exact (h.wk x.fromPoint).inductPathBeta x (by rw [Ty.atPath_drop]; exact u)

section
variable {x y : Tm S n m}

/-- The transport map out of a based identity type, as an actual function. -/
def Tm.pathMap (A : Ty S n m) (x : Tm S n m) (P : Ty S n (m+1)) (d y : Tm S n m) :
    Tm S n m := .app (.j (A.jType x (P.sub TSub.shift)) d) y

def Derivation.pathMap (h : IsType B (Γ.snoc A) P) (u : HasType B Γ x A)
    (v : HasType B Γ d (P.sub (TSub.one x))) (z : HasType B Γ y A) :
    HasType B Γ (.pathMap A x P d y) ((Ty.path A x y).arrow (P.sub (TSub.one y))) := by
  let w := u.jType (h.wk u.fromPoint)
  have k := Derivation.idElim (d := d) w u (by rw [Ty.atPath_drop]; exact v)
  have t := Derivation.app k z
  change HasType _ _ _ ((Ty.pi (A.fromPoint x) (P.sub TSub.shift)).sub (TSub.one y)) at t
  rw [Ty.sub, Ty.fromPoint_inst, Ty.shift_sub] at t
  exact t

theorem Tm.pathMap_sub (A : Ty S n m) (x : Tm S n m) (P : Ty S n (m+1)) (d y : Tm S n m)
    (σ : TSub S n m l) :
    (pathMap A x P d y).sub σ =
      pathMap (A.sub σ) (x.sub σ) (P.sub (TSub.lift σ)) (d.sub σ) (y.sub σ) := by
  simp only [pathMap, sub, Ty.jType_sub, Ty.shift_sub]

end
end RSTT.Ordinary
