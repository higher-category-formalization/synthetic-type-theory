import DirectedTriangle.Pairs

/-! The spine power is the strict pullback of the arrow displays. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


namespace Two
variable {Γ : Double.{u+1}} {m n : ℕ} (x y : Hom Γ Action.arrows.{u})
  (e : Action.finish.comp x = Action.start.comp y)

def elbow (z : (prod Γ Spine).level m n) := open Classical in
  if z.2.u = constAt 0 then (uncurry x).app (z.1,z.2.t) else (uncurry y).app (z.1,z.2.u)

theorem bottom (z : Γ.level m n) (t : Arrow m 1) :
    elbow x y (z,(bot true).app (n := n) t) = (uncurry x).app (z,t) :=
  ite_eq_left rfl

theorem right (e : Action.finish.comp x = Action.start.comp y) (z : Γ.level m n) (t : Arrow m 1) :
    elbow x y (z,(side true).app (n := n) t) = (uncurry y).app (z,t) := by
  by_cases h : t = constAt 0
  · subst t
    exact (bottom x y z (constAt 1)).trans (Hom.at e z)
  · exact ite_eq_right h

theorem casesSpine (z : Position true m) :
    z = (bot true).app (n := 0) z.t ∨ z = (side true).app (n := 0) z.u :=
  (z.spine rfl).imp (fun h => Position.ext rfl h) (fun h => Position.ext h rfl)

def paste (e : Action.finish.comp x = Action.start.comp y) :
    Hom (prod Γ Spine) Spaces.{u} where
  app z := elbow x y z
  nat := by
    rintro i j m n a b ⟨z,t⟩
    rcases casesSpine t with h|h
    · generalize t.t = v at h
      subst t
      exact (bottom x y (Γ.pull a b z) (v.comp a)).trans
        (((uncurry x).nat a b (z,v)).trans (congrArg (Spaces.pull a b) (bottom x y z v).symm))
    · generalize t.u = v at h
      subst t
      exact (right x y e (Γ.pull a b z) (v.comp a)).trans
        (((uncurry y).nat a b (z,v)).trans (congrArg (Spaces.pull a b) (right x y e z v).symm))

def combine (e : Action.finish.comp x = Action.start.comp y) := curry (paste x y e)

theorem one (e : Action.finish.comp x = Action.start.comp y) :
    leg1.comp (combine x y e) = x :=
  (congrArg curry (show (paste x y e).comp (base Γ (bot true)) = uncurry x from
    Hom.ext fun z => bottom x y z.1 z.2)).trans (curry_uncurry x)

theorem two (e : Action.finish.comp x = Action.start.comp y) :
    leg2.comp (combine x y e) = y :=
  (congrArg curry (show (paste x y e).comp (base Γ (side true)) = uncurry y from
    Hom.ext fun z => right x y e z.1 z.2)).trans (curry_uncurry y)

theorem by_edges {p q : Hom Γ H.{u}} (h : leg1.comp p = leg1.comp q)
    (k : leg2.comp p = leg2.comp q) : p = q := by
  apply Hom.ext
  intro m n z
  apply Hom.ext
  rintro i j ⟨v,t⟩
  rcases casesSpine t with d|d
  · generalize t.t = a at d
    subst t
    exact Hom.at (Hom.at h z) (v,a)
  · generalize t.u = a at d
    subst t
    exact Hom.at (Hom.at k z) (v,a)

abbrev l := Sec.drop Action.start.{u} Action.finish
abbrev r := (Sec.var Action.start.{u} Action.finish).map
theorem meet : Action.finish.comp l.{u} = Action.start.comp r := (Sec.var _ _).lies.symm
def elbows : Double.Equiv H.{u} Arrows where
  hom := Sec.extend leg1 ⟨leg2,rfl⟩
  inv := combine l r meet
  left z := Hom.at (by_edges (p := (combine l r meet).comp (Sec.extend leg1 ⟨leg2,rfl⟩))
    (q := .id _) (congrArg (fun v => Hom.comp v (Sec.extend leg1 ⟨leg2,rfl⟩)) (one l r meet))
      (congrArg (fun v => Hom.comp v (Sec.extend leg1 ⟨leg2,rfl⟩)) (two l r meet))) z
  right z := Subtype.ext (Prod.ext (Hom.at (one l r meet) z) (Hom.at (two l r meet) z))

def action : Hom (W.{u} false) Maps₂ := compare.comp (elbows.hom.comp forget)

theorem directed_two : Levelwise action.{u} := by
  have k : Comparison (elbows.hom.comp forget.{u}) forget :=
    ⟨⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,⟨elbows.inv,elbows.hom,elbows.right,elbows.left⟩,
      fun z => elbows.left _⟩
  exact comp ((weak_size.{u+1,0} k).mpr spine_weak) pair_weak
end Two

end
end RSTT.Simplicial.DirectedUniverse.Triangle
