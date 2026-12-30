import Foundation.RSTT.Tope.Laws

/-!
# Translation between theories over a fixed signature

Each source law needs a proof of its displayed sequent in the target.
Translation preserves the statement of a derivation. It gives a
one-way implication on entailments and makes no conservativity claim.
-/
namespace RSTT

variable {S : Signature} {T U V : Theory S} {n : Nat} {Ξ : CubeCtx S n}

/-- Choose a target proof for each source rule. -/
structure Theory.Translation (T U : Theory S) where
  realize (r : T.Rule) :
    Sequent U (T.law r).ctx (T.law r).premises (T.law r).conclusion

/-- Rebuild the logical rules and instantiate a derived target rule at
each use of a source law, recursively translating its premises. -/
def Deriv.translate {Φ : TopeCtx S n} {p : Tope S n}
    (d : Deriv T Ξ Φ p) (f : T.Translation U) : Deriv U Ξ Φ p :=
  match d with
  | .hyp i hp => .hyp i hp
  | .truth => .truth
  | .absurd a hp => .absurd (a.translate f) hp
  | .conj a b => .conj (a.translate f) (b.translate f)
  | .left a => .left (a.translate f)
  | .right a => .right (a.translate f)
  | .inl a hq => .inl (a.translate f) hq
  | .inr hp b => .inr hp (b.translate f)
  | .casesOr a b c => .casesOr (a.translate f) (b.translate f) (c.translate f)
  | .refl ht => .refl ht
  | .symm a => .symm (a.translate f)
  | .trans a b => .trans (a.translate f) (b.translate f)
  | .substEq hs ht a hp b => .substEq hs ht (a.translate f) hp (b.translate f)
  | .unit ht => .unit ht
  | .betaFst hs ht => .betaFst hs ht
  | .betaSnd hs ht => .betaSnd hs ht
  | .eta ht => .eta ht
  | .rule r fit ds =>
    (T.law r).toInference (f.realize r) fit (fun q i => (ds q i).translate f)

variable {Φ : TopeCtx S n} {p : Tope S n}

def Sequent.translate (d : Sequent T Ξ Φ p) (f : T.Translation U) : Sequent U Ξ Φ p :=
  ⟨d.context, d.proof.translate f⟩

theorem Entails.translate (d : Entails T Ξ Φ p) (f : T.Translation U) : Entails U Ξ Φ p :=
  d.elim fun e => ⟨e.translate f⟩

namespace Theory.Translation

def refl (T : Theory S) : T.Translation T := ⟨T.sequent⟩

def trans (f : T.Translation U) (g : U.Translation V) : T.Translation V :=
  ⟨fun r => (f.realize r).translate g⟩

def ofEmpty (U : Theory S) : Translation (Theory.empty S) U :=
  ⟨fun r => Empty.elim r⟩

end Theory.Translation
end RSTT
