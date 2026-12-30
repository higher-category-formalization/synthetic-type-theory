import Foundation.RSTT.Ordinary.Regularity

/-!
The two β conclusions in Figure 3 have an extra hypothesis. Recover
them by inserting that hypothesis below each branch assumption. In the
other direction an equality in the branch restricts along a proof of
the branch by Derivation.cut. The last result uses explicit glue congruence.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {p q : Tope S n}

variable {A : Ty S n m} {a b : Tm S n m}

private def under {r : Tope S n} {z : Judgment S n m} (h : WF B.cube B.faces)
    (hp : Form B.cube p) (hr : Form B.cube r) (d : Derivation (B.add r) Γ z) :
    Derivation ((B.add p).add r) Γ z := by
  have w := (h.cons hp).cons hr
  refine d.changeFaces w (fun s i => bySlot w ?_)
  cases i with
  | here => exact .here
  | there j => exact .there (.there j)

def Derivation.displayedLeft (u : Holds B (.disj p q)) (c : Derivation B Γ (.ty A))
    (x : Derivation (B.add p) Γ (.tm a A)) (y : Derivation (B.add q) Γ (.tm b A))
    (e : Derivation (B.add (.conj p q)) Γ (.eq a b A)) :
    Derivation (B.add p) Γ (.eq (.glue p q a b) a A) :=
  let h := u.context
  let f := leftForm u
  .betaL (bySlot (h.cons f) .here) (u.weaken f)
    (c.changeFaces (h.cons f) fun _ i => bySlot (h.cons f) (.there i))
    (under h f f x) (under h f (rightForm u) y) (under h f (overlapForm u) e)

def Derivation.displayedRight (u : Holds B (.disj p q)) (c : Derivation B Γ (.ty A))
    (x : Derivation (B.add p) Γ (.tm a A)) (y : Derivation (B.add q) Γ (.tm b A))
    (e : Derivation (B.add (.conj p q)) Γ (.eq a b A)) :
    Derivation (B.add q) Γ (.eq (.glue p q a b) b A) :=
  let h := u.context
  let f := rightForm u
  .betaR (bySlot (h.cons f) .here) (u.weaken f)
    (c.changeFaces (h.cons f) fun _ i => bySlot (h.cons f) (.there i))
    (under h f (leftForm u) x) (under h f f y) (under h f (overlapForm u) e)

def Derivation.fromBranch {v : Tm S n m} {r : Tope S n} (hr : Holds B r)
    (displayed : Derivation (B.add r) Γ (.eq (.glue p q a b) v A)) :
    Derivation B Γ (.eq (.glue p q a b) v A) :=
  displayed.cut hr

def Derivation.localEq (u : Holds B (.disj p q)) (x : Derivation B Γ (.tm a A)) (y : Derivation B Γ (.tm b A))
    (e : Derivation (B.add p) Γ (.eq a b A)) (f : Derivation (B.add q) Γ (.eq a b A)) :
    Derivation B Γ (.eq a b A) :=
  let r := x.regular
  let h := overlapForm u
  .trans (.eta u x) (.trans
    (.glueEq u r.out e f (.refl (x.addHyp r.ctx h)) (.refl (y.addHyp r.ctx h)))
    (.sym (.eta u y)))

end RSTT.Ordinary
