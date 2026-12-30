import Foundation.RSTT.Ordinary.Derived.Currying

/-!
# Internal maps for dependent currying

Reindexing commutes with both operations. Abstract over an arbitrary
function to obtain a pair of maps in the object language.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

variable {C : Ty S n (m+1)} {f g : Tm S n m}

theorem TSub.pack_comp (σ : TSub S n m l) :
    comp pack (lift (lift σ)) = comp (lift σ) pack := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change lift (lift σ) i.succ.succ = (lift σ i.succ).sub pack
    rw [lift_succ, lift_succ, Tm.sub_comp, Tm.sub_comp]
    rfl

theorem TSub.split_comp (σ : TSub S n m l) :
    comp split (lift σ) = comp (lift (lift σ)) split := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change lift σ i.succ = (lift (lift σ) i.succ.succ).sub split
      rw [lift_succ, lift_succ, lift_succ, Tm.sub_comp, Tm.sub_comp]
      rfl

theorem Ty.curried_sub (A : Ty S n m) (P C : Ty S n (m+1)) (σ : TSub S n m l) :
    (A.curried P C).sub σ =
      (A.sub σ).curried (P.sub (TSub.lift σ)) (C.sub (TSub.lift σ)) := by
  simp only [curried, sub, sub_comp, TSub.pack_comp]

theorem Tm.expand_sub (f : Tm S n m) (σ : TSub S n m l) :
    f.expand.sub (TSub.lift σ) = (f.sub σ).expand := by
  simp only [expand, sub, shift_sub]
  rfl

theorem Tm.curry_sub (f : Tm S n m) (σ : TSub S n m l) :
    f.curry.sub σ = (f.sub σ).curry := by
  unfold curry
  simp only [sub, sub_comp, TSub.pack_comp, ← expand_sub]

theorem Tm.uncurry_sub (g : Tm S n m) (σ : TSub S n m l) :
    g.uncurry.sub σ = (g.sub σ).uncurry := by
  unfold uncurry
  simp only [sub, sub_comp, TSub.split_comp, ← expand_sub]

def Ty.arrow (X Y : Ty S n m) : Ty S n m := .pi X (Y.sub TSub.shift)
def Tm.curryMap : Tm S n m := .lam (Tm.var 0).curry
def Tm.uncurryMap : Tm S n m := .lam (Tm.var 0).uncurry
def Tm.identity : Tm S n m := .lam (.var 0)
def Tm.compose (g f : Tm S n m) : Tm S n m :=
  .lam (.app (g.sub TSub.shift) (.app (f.sub TSub.shift) (.var 0)))

theorem Ty.drop_inst (X : Ty S n m) (a : Tm S n m) :
    (X.sub TSub.shift).sub (TSub.one a) = X := by
  rw [Ty.sub_comp]
  exact X.sub_id

namespace Derivation

def uncurried (c : IsType B (Γ.snoc (.sigma A P)) C) :
    IsType B Γ (.pi (.sigma A P) C) :=
  .piF c.regular.ctx.openCtx.2 c

def curryMapBody (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B (Γ.snoc (.pi (.sigma A P) C)) (Tm.var 0).curry
      ((A.curried P C).sub TSub.shift) := by
  let w := Derivation.snoc c.uncurried.regular.ctx c.uncurried
  rw [Ty.curried_sub]
  exact (Derivation.var w 0).curry

def uncurryMapBody (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B (Γ.snoc (A.curried P C)) (Tm.var 0).uncurry
      ((Ty.pi (.sigma A P) C).sub TSub.shift) := by
  let w := Derivation.snoc c.curried.regular.ctx c.curried
  have x : HasType B _ (.var 0) ((A.curried P C).sub TSub.shift) := .var w 0
  rw [Ty.curried_sub] at x
  exact ((c.uncurried.weaken w).openPi.2).uncurry x

def curryMap (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B Γ Tm.curryMap (.arrow (.pi (.sigma A P) C) (A.curried P C)) :=
  .lam c.uncurried c.curryMapBody

def uncurryMap (c : IsType B (Γ.snoc (.sigma A P)) C) :
    HasType B Γ Tm.uncurryMap (.arrow (A.curried P C) (.pi (.sigma A P) C)) :=
  .lam c.curried c.uncurryMapBody

def curryBeta (u : HasType B Γ f (.pi (.sigma A P) C)) :
    TmEq B Γ (.app .curryMap f) f.curry (A.curried P C) := by
  let c := u.regular.out.openPi.2
  have e := Derivation.piBeta c.uncurried c.curryMapBody u
  rw [Tm.curry_sub, Ty.drop_inst] at e
  exact e

def uncurryBeta (c : IsType B (Γ.snoc (.sigma A P)) C) (v : HasType B Γ g (A.curried P C)) :
    TmEq B Γ (.app .uncurryMap g) g.uncurry (.pi (.sigma A P) C) := by
  have e := Derivation.piBeta c.curried c.uncurryMapBody v
  rw [Tm.uncurry_sub, Ty.drop_inst] at e
  exact e

def leftInverse (u : HasType B Γ f (.pi (.sigma A P) C)) :
    TmEq B Γ (.app .uncurryMap (.app .curryMap f)) f (.pi (.sigma A P) C) := by
  let c := u.regular.out.openPi.2
  have e := (Derivation.refl c.uncurryMap).appCongr u.curryBeta
  rw [Ty.drop_inst] at e
  exact .trans e (.trans (c.uncurryBeta u.curry) u.uncurryCurry)

def rightInverse (c : IsType B (Γ.snoc (.sigma A P)) C) (v : HasType B Γ g (A.curried P C)) :
    TmEq B Γ (.app .curryMap (.app .uncurryMap g)) g (A.curried P C) := by
  have e := (Derivation.refl c.curryMap).appCongr (c.uncurryBeta v)
  rw [Ty.drop_inst] at e
  exact .trans e (.trans (c.uncurry v).curryBeta (c.curryUncurry v))

def uncurryComposeCurry (c : IsType B (Γ.snoc (.sigma A P)) C) :
    TmEq B Γ (.compose .uncurryMap .curryMap) .identity
      (.arrow (.pi (.sigma A P) C) (.pi (.sigma A P) C)) :=
  let w := Derivation.snoc c.uncurried.regular.ctx c.uncurried
  .lamEq c.uncurried (Derivation.var w 0).leftInverse

def curryComposeUncurry (c : IsType B (Γ.snoc (.sigma A P)) C) :
    TmEq B Γ (.compose .curryMap .uncurryMap) .identity
      (.arrow (A.curried P C) (A.curried P C)) := by
  let w := Derivation.snoc c.curried.regular.ctx c.curried
  have x : HasType B _ (.var 0) ((A.curried P C).sub TSub.shift) := .var w 0
  rw [Ty.curried_sub] at x
  refine .lamEq c.curried ?_
  rw [Ty.curried_sub]
  exact ((c.uncurried.weaken w).openPi.2).rightInverse x

end Derivation

end RSTT.Ordinary
