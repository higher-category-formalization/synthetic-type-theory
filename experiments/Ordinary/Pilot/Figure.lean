import Pilot.Regularity

/-!
The two β conclusions in Figure 3 have an extra hypothesis. Recover
them by inserting that hypothesis below each branch assumption. In the
other direction an equality in the branch restricts along a proof of
the branch by D.cut. The last result uses explicit glue congruence.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {p q : Tope sig n}

variable {A : Ty n m} {a b : Tm n m}

private def under {r : Tope sig n} {z : J n m} (h : WF B.cube B.faces)
    (hp : Form B.cube p) (hr : Form B.cube r) (d : D (B.add r) Γ z) :
    D ((B.add p).add r) Γ z := by
  have w := (h.cons hp).cons hr
  refine d.changeFaces w (fun s i => Entails.hyp w ?_)
  rcases List.mem_cons.mp i with rfl | j
  · exact .head _
  · exact .tail _ (.tail _ j)

def D.displayedLeft (u : Holds B (.disj p q)) (c : D B Γ (.ty A))
    (x : D (B.add p) Γ (.tm a A)) (y : D (B.add q) Γ (.tm b A))
    (e : D (B.add (.conj p q)) Γ (.eq a b A)) :
    D (B.add p) Γ (.eq (.glue p q a b) a A) :=
  let h := u.regular.1
  let f := leftForm u
  .betaL (Entails.hyp (h.cons f) (.head _)) (u.weaken f)
    (c.changeFaces (h.cons f) fun _ i => Entails.hyp (h.cons f) (.tail _ i))
    (under h f f x) (under h f (rightForm u) y) (under h f (overlapForm u) e)

def D.displayedRight (u : Holds B (.disj p q)) (c : D B Γ (.ty A))
    (x : D (B.add p) Γ (.tm a A)) (y : D (B.add q) Γ (.tm b A))
    (e : D (B.add (.conj p q)) Γ (.eq a b A)) :
    D (B.add q) Γ (.eq (.glue p q a b) b A) :=
  let h := u.regular.1
  let f := rightForm u
  .betaR (Entails.hyp (h.cons f) (.head _)) (u.weaken f)
    (c.changeFaces (h.cons f) fun _ i => Entails.hyp (h.cons f) (.tail _ i))
    (under h f (leftForm u) x) (under h f f y) (under h f (overlapForm u) e)

def D.fromBranch {v : Tm n m} {r : Tope sig n} (hr : Holds B r)
    (displayed : D (B.add r) Γ (.eq (.glue p q a b) v A)) :
    D B Γ (.eq (.glue p q a b) v A) :=
  displayed.cut hr

def D.localEq (u : Holds B (.disj p q)) (x : D B Γ (.tm a A)) (y : D B Γ (.tm b A))
    (e : D (B.add p) Γ (.eq a b A)) (f : D (B.add q) Γ (.eq a b A)) :
    D B Γ (.eq a b A) :=
  let r := x.regular
  let h := overlapForm u
  .trans (.eta u x) (.trans
    (.glueEq u r.out e f (.refl (x.addHyp r.ctx h)) (.refl (y.addHyp r.ctx h)))
    (.sym (.eta u y)))

end Pilot
