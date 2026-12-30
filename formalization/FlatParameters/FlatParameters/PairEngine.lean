import FlatParameters.JoinPaths
import FlatParameters.Recognition

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

/-- Transport into a Σ family produces a type headed by the
application of the motive. Check its computation before projecting. -/
def decompose (f : Engine) (s : Scope) (t : Code) : Answer s t :=
  match t with
  | .one .fst x => do
    let some k := f s x | none
    match k with
    | ⟨.bind .sigma _ _,h⟩ => return ⟨_,.fst h⟩
    | ⟨a,h⟩ => do
      let ⟨.bind .sigma b c,e⟩ := reduce 60 a | none
      let some ⟨_,m⟩ := sortOf f s (.bind .sigma b c) | none
      return ⟨_,.fst (h.conv m e)⟩
  | u => step f s u
def run : Nat → Engine
  | 0 => fun _ _ => none
  | n+1 => decompose (run n)
def valid (t a : Expr) := (check (run 85) .empty (embed t) a).isSome
theorem checked {t a : Expr} (h : valid t a) : Every .empty t a := by
  have k := ((check (run 85) .empty (embed t) a).get h).down
  rw [raw_embed] at k
  exact k

end RSTT.FlatParameters.Derivation.PairPaths
