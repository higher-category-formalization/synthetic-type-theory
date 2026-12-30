import Pilot.Regression

/-!
The same glued term after two point substitutions. At zero the faces
coincide. At one the left branch is contradictory. Also use branch
computation and local equality to convert an identity proof.
-/
open RSTT RSTT.Simplicial
namespace Pilot.Example

def origin : Base 0 := ⟨intervalCtx 0, []⟩

theorem collapse (p : Point sig 0) (h : Typed origin.cube p interval) :
    MapB base origin (fun _ => p) := by
  refine ⟨fun _ => h, WF.nil, ?_⟩
  intro r i
  rcases List.mem_cons.mp i with rfl | j
  · exact ⟨⟨WF.nil, leRefl h⟩⟩
  · rcases List.mem_cons.mp j with rfl | k
    · exact ⟨⟨WF.nil, leRefl h⟩⟩
    · cases k

def coincident : D origin (Θ.ps (fun _ => zero))
    (.tm (.glue (le zero zero) (le zero zero) ((output s).ps (fun _ => zero))
      ((output t).ps (fun _ => zero))) (result.ps (fun _ => zero))) :=
  substitutedGlue.rebase (collapse zero typedZero)

def atOne : D origin (Θ.ps (fun _ => one))
    (.tm (.glue (le one zero) (le zero one) ((output s).ps (fun _ => one))
      ((output t).ps (fun _ => one))) (result.ps (fun _ => one))) :=
  substitutedGlue.rebase (collapse one typedOne)

theorem impossible : Holds (origin.add (le one zero)) .bot :=
  let f := leForm (Ξ := origin.cube) typedOne typedZero
  ⟨⟨WF.nil.cons f, distinct (leAntisymm (lower typedOne) (.hyp .here f))⟩⟩

def deadBranch : D (origin.add (le one zero)) (Θ.ps (fun _ => one))
    (.eq ((output s).ps (fun _ => one)) .abort (result.ps (fun _ => one))) :=
  .abortEq impossible ((simultaneous.rebase (collapse one typedOne)).regular.out.2.1.addHyp
    atOne.regular.ctx (leForm typedOne typedZero))

def localUnit : D base Θ (.eq (paint s .unit) .unit .unit) :=
  let u := cover (B := base) valid hs
  let x := D.unit (target.weaker (leftForm u))
  let y := D.unit (target.weaker (rightForm u))
  let e := D.refl (D.unit (target.weaker (overlapForm u)))
  let c := D.unitF target
  D.localEq u (.glue u c x y e) (.unit target)
    (D.displayedLeft u c x y e) (D.displayedRight u c x y e)

def converted : D base Θ (.tm (.refl .unit) (F s)) :=
  .conv (.introId (.unit target)) (.pathEq (.tyRefl (.unitF target))
    (.sym localUnit) (.refl (.unit target)))

end Pilot.Example
