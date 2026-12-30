import DirectedInverse
import ReedyModel.Restriction

/-! The spine and the full two-simplex in interval coordinates.
The horizontal sweep towards the second edge preserves both shapes. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


/-- A pair of ordered interval coordinates. The vertex labels are
(0,0), (1,0) and (1,1). When thin, only the two short sides remain. -/
structure Position (thin : Bool) (m : ℕ) where
  t : Arrow m 1
  u : Arrow m 1
  le : ∀ i, u i ≤ t i
  spine : thin = true → u = constAt 0 ∨ t = constAt 1

variable {s : Bool} {m n k l : ℕ}

theorem Position.ext {x y : Position s m} (e : x.t = y.t) (d : x.u = y.u) : x = y := by
  cases x; cases y; cases e; cases d; rfl

def region (s : Bool) : Double where
  level m _ := Position s m
  pull i _ z := ⟨z.t.comp i,z.u.comp i,fun a => z.le (i a),by
    intro h
    rcases z.spine h with g|g
    · left; rw [g]; rfl
    · right; rw [g]; rfl⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

abbrev Full := region false
abbrev Spine := region true

def inc : Hom Spine Full where
  app z := ⟨z.t,z.u,z.le,fun h => Bool.noConfusion h⟩
  nat _ _ _ := rfl

def bot (s : Bool) : Hom intervalObject (region s) where
  app t := ⟨t,constAt 0,fun _ => Fin.zero_le _,fun _ => .inl rfl⟩
  nat _ _ _ := rfl

def side (s : Bool) : Hom intervalObject (region s) where
  app t := ⟨constAt 1,t,fun _ => Fin.le_last _,fun _ => .inr rfl⟩
  nat _ _ _ := rfl

def diag : Hom intervalObject Full where
  app t := ⟨t,t,fun _ => le_rfl,fun h => Bool.noConfusion h⟩
  nat _ _ _ := rfl

def origin (s : Bool) : Position s m := ⟨constAt 0,constAt 0,fun _ => le_rfl,fun _ => .inl rfl⟩
def corner (s : Bool) : Position s m := ⟨constAt 1,constAt 0,fun _ => Fin.zero_le _,fun _ => .inl rfl⟩
def terminalPt (s : Bool) : Position s m := ⟨constAt 1,constAt 1,fun _ => le_rfl,fun _ => .inr rfl⟩

theorem at_first (z : Position s m) (e : z.t = constAt 0) : z = origin s := by
  refine Position.ext e (Arrow.ext fun a => le_antisymm ?_ (Fin.zero_le _))
  exact (z.le a).trans (le_of_eq (congrArg (fun v : Arrow m 1 => v a) e))

theorem at_last (z : Position s m) (e : z.u = constAt 1) : z = terminalPt s := by
  refine Position.ext (Arrow.ext fun a => le_antisymm (Fin.le_last _) ?_) e
  exact le_trans (le_of_eq (congrArg (fun v : Arrow m 1 => v a) e.symm)) (z.le a)

theorem vertices (z : Position s 0) :
    z = origin s ∨ z = corner s ∨ z = terminalPt s := by
  rcases Sweep.endpoints z.t with h|h
  · exact .inl (at_first z h)
  rcases Sweep.endpoints z.u with k|k
  · exact .inr (.inl (Position.ext h k))
  exact .inr (.inr (at_last z k))

def advance (z : Position s m) (v : Arrow m 1) : Position s m :=
  ⟨Sweep.later z.t v,z.u,fun a => (z.le a).trans (le_max_left _ _),by
    intro h
    rcases z.spine h with e|e
    · exact .inl e
    right
    rw [e]
    exact Arrow.ext fun _ => max_eq_left (Fin.le_last _)⟩

theorem advance_zero (z : Position s m) : advance z (constAt 0) = z :=
  Position.ext (Arrow.ext fun _ => max_eq_left (Fin.zero_le _)) rfl

theorem advance_one (z : Position s m) :
    advance z (constAt 1) = (side s).app (n := 0) z.u :=
  Position.ext (Arrow.ext fun _ => max_eq_right (Fin.le_last _)) rfl

theorem advance_first (t : Arrow m 1) :
    advance (origin s) t = (bot s).app (n := 0) t :=
  Position.ext (Arrow.ext fun _ => max_eq_right (Fin.zero_le _)) rfl

theorem advance_side (t v : Arrow m 1) :
    advance ((side s).app (n := 0) t) v = (side s).app (n := 0) t :=
  Position.ext (Arrow.ext fun _ => max_eq_left (Fin.le_last _)) rfl


end
end RSTT.Simplicial.DirectedUniverse.Triangle
