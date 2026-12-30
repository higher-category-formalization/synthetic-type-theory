import FlatParameters.MatchingLine

/-! Specialize open expressions before placing them in the two comparison squares. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame actual)
def model : Frame := ⟨free 0,free 1,free 1,free 2,free 0,free 3,free 3,free 4⟩
def self := free 5
def fam := free 6
def sec := free 7
def setupScope : Scope :=
  let s := Scope.empty.bind (.univ 0)
  let s := s.bind (model.i 1)
  let s := s.bind (arr model.i (arr model.i model.i) 2)
  let s := s.bind (Horn.lowerBound model.i model.b model.m 3)
  let s := s.bind (Horn.unique model.i model.m 4)
  s.bind (reflexive model 5)
def fullScope : Scope :=
  (setupScope.bind (arr model.i (U 0) 6)).bind (model.sectionOf fam 7)
def realize : Sub
  | 0 => .basic .leSelf
  | 1 => .basic .orderUnique
  | 2 => .basic .botLe
  | 3 => .basic .meet
  | 4 => .basic .lo
  | _ => .basic .interval

theorem fits (Γ : Env) : SubOK setupScope.env Γ realize := by
  intro i t ρ h
  have l : i < 6 := h.2.1
  match i with
  | 0 => have e : t = (reflexive model 6) := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .leSelf
  | 1 => have e : t = (Horn.unique model.i model.m 6) := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .orderUnique
  | 2 => have e : t = (Horn.lowerBound model.i model.b model.m 6) := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .botLe
  | 3 => have e : t = (arr model.i (arr model.i model.i) 6) := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .meet
  | 4 => have e : t = model.i 6 := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .lo
  | 5 => have e : t = .univ 0 := by exact (Option.some.inj h.1).symm
         subst t; exact .basic .interval
  | n+6 => omega

def valid (x t : Expr) := (check (colimits 100) fullScope (embed x) t).isSome
def substLine := FlatParameters.lift (FlatParameters.lift realize)
theorem checkedHere {x t : Expr} (Γ : Env) (h : valid x t) :
    Judges (env Γ) (sub substLine (shift 0 x)) (sub substLine (shift 0 t)) := by
  have p := ((check (colimits 100) fullScope (embed x) t).get h).down
  rw [raw_embed] at p
  have e : Rises 0 fullScope.env fullScope.env := by
    intro i ρ t h
    have : ∀ z, shift 0 z = z := by
      intro z
      induction z <;> simp [shift, *]
      cases ‹Binary› <;> simp [opAt]
    rw [this]
    exact h
  have b : SubOK fullScope.env (env Γ) substLine :=
    SubOK.under (μ:=.plain) (b:=model.sectionOf fam 7)
      (SubOK.under (μ:=.plain) (b:=arr model.i (U 0) 6) (fits Γ))
  exact (p e).replace b

end RSTT.FlatParameters.Derivation.Matching
