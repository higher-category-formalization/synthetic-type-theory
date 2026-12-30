import Foundation.RSTT.Ordinary.Combined

/-!
# Ordered signatures of dependent type declarations

Slots count from the start. A declaration may refer to earlier entries, including
under point or term binders, but it has no access to its own slot. Extending
the signature keeps every old substitution and term unchanged.
-/
namespace RSTT
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}

/-- The prefix inclusion leaves tope judgments unchanged. -/
def Language.append (T : Language S) (ds : List (Arity S)) : Language S :=
  ⟨T.topes, T.entries ++ ds⟩

def Ordinary.Base.append (B : Base T n) (ds : List (Arity S)) : Base (T.append ds) n :=
  ⟨B.cube, B.faces⟩

theorem Language.keep {i : Nat} {D : Arity S} (e : T.entries[i]? = some D) (ds : List (Arity S)) :
    (T.append ds).entries[i]? = some D := by
  have hi : i < T.entries.length := by
    apply Decidable.byContradiction
    intro h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at e
    contradiction
  simp only [append, List.getElem?_append_left hi, e]

def Classifying.BaseEq.append (ds : List (Arity S)) {n k : Nat}
    {B : Base T n} {U : Base T k} {ρ η : PSub S n k}
    (e : Classifying.BaseEq B U ρ η) :
    Classifying.BaseEq (B.append ds) (U.append ds) ρ η :=
  match e with
  | .refl p => .refl ⟨p.typed, p.wf, p.faces⟩
  | .symm r => .symm (r.append ds)
  | .trans r f => .trans (r.append ds) (f.append ds)
  | .comp r f => .comp (r.append ds) (f.append ds)
  | .point (.whole a b h) => .point (.whole a b h)
  | .point (.onShape a b u v h) => .point (.onShape a b u v h)

namespace Ordinary

set_option maxHeartbeats 2000000 in
def Derivation.append (ds : List (Arity S)) {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
    {z : Judgment S n m} (d : Derivation B Γ z) : Derivation (B.append ds) Γ z :=
  match d with
  | .nil h => .nil h
  | .snoc w a => .snoc (w.append ds) (a.append ds)
  | .var w i => .var (w.append ds) i
  | .symbolF e w f u => .symbolF (Language.keep e ds) (w.append ds)
      ⟨f.typed, f.wf, f.faces⟩ (fun j => (u j).append ds)
  | .symbolEq e l r h u => .symbolEq (Language.keep e ds) (l.append ds) (r.append ds) (h.append ds)
      (fun j => (u j).append ds)
  | .unitF w => .unitF (w.append ds)
  | .pathF c x y => .pathF (c.append ds) (x.append ds) (y.append ds)
  | .piF a p => .piF (a.append ds) (p.append ds)
  | .sigmaF a p => .sigmaF (a.append ds) (p.append ds)
  | .lam a b => .lam (a.append ds) (b.append ds)
  | .app f x => .app (f.append ds) (x.append ds)
  | .pair a p x y => .pair (a.append ds) (p.append ds) (x.append ds) (y.append ds)
  | .fst w => .fst (w.append ds)
  | .snd w => .snd (w.append ds)
  | .piEq a e g => .piEq (a.append ds) (e.append ds) (g.append ds)
  | .sigmaEq a e g => .sigmaEq (a.append ds) (e.append ds) (g.append ds)
  | .reflEq e => .reflEq (e.append ds)
  | .lamEq a b => .lamEq (a.append ds) (b.append ds)
  | .appEq e x h => .appEq (e.append ds) (x.append ds) (h.append ds)
  | .pairEq a p x y h => .pairEq (a.append ds) (p.append ds) (x.append ds) (y.append ds) (h.append ds)
  | .fstEq e => .fstEq (e.append ds)
  | .sndEq e h => .sndEq (e.append ds) (h.append ds)
  | .piBeta a b x => .piBeta (a.append ds) (b.append ds) (x.append ds)
  | .piEta f => .piEta (f.append ds)
  | .fstBeta a p x y => .fstBeta (a.append ds) (p.append ds) (x.append ds) (y.append ds)
  | .sndBeta a p x y h => .sndBeta (a.append ds) (p.append ds) (x.append ds) (y.append ds) (h.append ds)
  | .sigmaEta w => .sigmaEta (w.append ds)
  | .unit w => .unit (w.append ds)
  | .idElim r x d => .idElim (r.append ds) (x.append ds) (d.append ds)
  | .jBeta r x d => .jBeta (r.append ds) (x.append ds) (d.append ds)
  | .jEq r e x f d => .jEq (r.append ds) (e.append ds) (x.append ds) (f.append ds) (d.append ds)
  | .introId x => .introId (x.append ds)
  | .conv x e => .conv (x.append ds) (e.append ds)
  | .tyRefl x => .tyRefl (x.append ds)
  | .tySym e => .tySym (e.append ds)
  | .tyTrans e g => .tyTrans (e.append ds) (g.append ds)
  | .pathEq e f g => .pathEq (e.append ds) (f.append ds) (g.append ds)
  | .refl x => .refl (x.append ds)
  | .sym e => .sym (e.append ds)
  | .trans e g => .trans (e.append ds) (g.append ds)
  | .eqConv e h => .eqConv (e.append ds) (h.append ds)
  | .abort u x => .abort u (x.append ds)
  | .abortEq u x => .abortEq u (x.append ds)
  | .glue u c x y e => .glue u (c.append ds) (x.append ds) (y.append ds) (e.append ds)
  | .betaL v u c x y e => .betaL v u (c.append ds) (x.append ds) (y.append ds) (e.append ds)
  | .betaR v u c x y e => .betaR v u (c.append ds) (x.append ds) (y.append ds) (e.append ds)
  | .eta u x => .eta u (x.append ds)
  | .glueEq u c x y e g => .glueEq u (c.append ds) (x.append ds) (y.append ds) (e.append ds) (g.append ds)
  | .extF j w c a => .extF j (w.append ds) (c.append ds) (a.append ds)
  | .extIntro j w c a b r => .extIntro j (w.append ds) (c.append ds) (a.append ds) (b.append ds) (r.append ds)
  | .extEq j w c a => .extEq j (w.append ds) (c.append ds) (a.append ds)
  | .extLamEq j w c a b r => .extLamEq j (w.append ds) (c.append ds) (a.append ds) (b.append ds) (r.append ds)
  | .extBeta j w c a b r hs u => .extBeta j (w.append ds) (c.append ds) (a.append ds) (b.append ds) (r.append ds) hs u
  | .evalAt a hs u c => .evalAt (a.append ds) hs u (c.append ds)
  | .boundary a hs u => .boundary (a.append ds) hs u
  | .evalEq a hs u => .evalEq (a.append ds) hs u
  | .extEta a => .extEta (a.append ds)
  | .point hs ht e a => .point hs ht e (a.append ds)
  | .pointOn hs ht u v e a => .pointOn hs ht u v e (a.append ds)
  | .star a tail e => .star (a.append ds) tail (e.append ds)

end Ordinary

/-- A finite list of arities checked in declaration order. -/
inductive Language.Valid {S : Signature} : Language S → Type 1 where
  | bare (U : Theory S) : Language.Valid U.bare
  | snoc {T : Language S} (v : Language.Valid T) {D : Arity S}
      (w : WFContext (arityBase T D) D.tel) : Language.Valid (T.append [D])

def Language.Valid.lookup {T : Language S} {i : Nat} {D : Arity S} (v : T.Valid)
    (e : T.entries[i]? = some D) : WFContext (arityBase T D) D.tel := by
  match v with
  | .bare _ => simp [Theory.bare] at e
  | @Language.Valid.snoc _ R old E w =>
    change (R.entries ++ [E])[i]? = some D at e
    by_cases h : i < R.entries.length
    · rw [List.getElem?_append_left h] at e
      exact (old.lookup e).append [E]
    · rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at e
      cases he : i - R.entries.length with
      | zero =>
        simp [he] at e
        subst D
        exact w.append [E]
      | succ k => simp [he] at e

namespace Ordinary

variable {D : Arity S} {i : Nat} {B : Base T n} {Γ : Ctx S n m}

/-- The rule stated with the usual mixed-substitution judgment. -/
def useSymbol (e : T.entries[i]? = some D)
    {f : Subst S D.n D.m n m} (u : Subst.Typed (arityBase T D) D.tel B Γ f) :
    IsType B Γ (.symbol i f.points f.terms) :=
  .symbolF e u.terms.target u.base fun j => by
    have h := u.terms.vars j
    rw [Ctx.lookup_ps] at h
    exact h

def generic (v : T.Valid) (e : T.entries[i]? = some D) :
    IsType (arityBase T D) D.tel (.symbol i Point.var Tm.var) :=
  useSymbol e (.id (v.lookup e))

/-- Ordinary signature substitution acts on a symbol by composition.
Neither judgmental equality nor transport is needed for this raw law. -/
theorem symbol_comp {k l} (i : Nat) (f : Subst S D.n D.m n m) (g : Subst S n m k l) :
    g.act (.ty (.symbol i f.points f.terms)) =
      .ty (.symbol i (f.comp g).points (f.comp g).terms) := rfl

theorem bare_no_symbol {U : Theory S} {B : Base U.bare n}
    {k l : Nat} {ρ : PSub S k n} {σ : TSub S n l m} :
    ¬ Derivable B Γ (.ty (.symbol i ρ σ)) := by
  rintro ⟨d⟩
  generalize h : Ty.symbol i ρ σ = A at d
  cases d <;> try contradiction


end Ordinary
end RSTT
