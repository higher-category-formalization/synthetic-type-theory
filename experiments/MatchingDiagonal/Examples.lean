import FlatParameters.MatchingDiagonal

/-! Two clients in the interval syntax. The second uses an actual
hypothesis in the open context of a family and a section. -/
namespace RSTT.FlatParameters.Derivation.MatchingClient
open TT TT.Form

def family (a f : Form) := lam TT.simplex fun z =>
  Form.sum (app a (fst z)) fun x => arr (eq (fst (snd z)) lo) (eq x (app f (fst z)))
def condition (a f : Form) :=
  let d := family a f
  let sections := all TT.simplex (app d)
  let along := lam I fun i => app d (app TT.diagonal i)
  isEquiv sections (all I (app along))
    (lam sections fun t => lam I fun i => app t (app TT.diagonal i))

def forward := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (TT.localEdge a f) (condition a f)
def backward := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (condition a f) (TT.localEdge a f)

example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat) RelativeGluing.diagonalOp (forward 0) :=
  RelativeGluing.diagonalRuleTyped _
example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat) RelativeGluing.localOp (backward 0) :=
  RelativeGluing.localRuleTyped _

def here (Γ : Env) := (Γ.bind (arr I (U 0) 0)).bind (TT.dsections (free 0) 1)
def edge := TT.localEdge (free 0) (free 1) 2
def test := condition (free 0) (free 1) 2
example (Γ : Env) (p : Expr) (h : Judges (here Γ) p edge) :
    ∃ t, Judges (here Γ) t test := by
  have k := ((RelativeGluing.diagonalRuleTyped (here Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  exact ⟨_,k.app h⟩

example (Γ : Env) (p : Expr) (h : Judges (here Γ) p test) :
    ∃ t, Judges (here Γ) t edge := by
  have k := ((RelativeGluing.localRuleTyped (here Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  exact ⟨_,k.app h⟩
end RSTT.FlatParameters.Derivation.MatchingClient
