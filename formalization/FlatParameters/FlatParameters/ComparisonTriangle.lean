import FlatParameters.ComparisonInsertion

/-! The original triangle query factors through the two-simplex
from the uniform family. Only the test on that family is needed. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Threshold Transpose Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 4100000
variable {Γ : Env} {f q z : Expr}

def appendHead (n : Nat) (u x t h : Expr) :=
  Expr.pack (Clipped.sectionType (n+1) u) x (.pack (Clipped.tailType n u x) t h)

theorem appendHeadTyped {u x t h : Expr} (n : Nat)
    (hu : Judges Γ u eye) (hx : Judges Γ x eye)
    (ht : Judges Γ t (Clipped.sectionType n x)) (hh : Judges Γ h (below x u)) :
    Judges Γ (appendHead n u x t h) (Clipped.sectionType (n+1) u) := by
  have a : Judges Γ (Clipped.tailType n u x) (.univ 0) :=
    .sigma (Clipped.sectionTyped n hx) ((belowTyped hx hu).wk _)
  refine .pack (Clipped.sectionTyped (n+1) hu) hx ?_
  change Judges Γ _ (Expr.subst 0 x (Clipped.tailType n (u.wk 0) (.var 0)))
  rw [Clipped.at_head]
  refine .pack a ht ?_
  rw [Expr.sub_wk]
  exact hh

def addProofs (z : Expr) :=
  let x := Triangle.first z
  let y := Triangle.second z
  appendHead 1 (.basic .hi) x (appendHead 0 x y (.one .refl (.basic .lo))
    (.one .snd (.one .snd z))) (.two .app (.basic .leTop) x)

def includeTriangle := Expr.bind .lam Triangle.shape (addProofs (.var 0))

theorem includeTyped (Γ : Env) :
    Judges Γ includeTriangle (Triangle.shape.fn (Clipped.shape 2)) := by
  have z := Judges.here (Γ:=Γ) (a:=Triangle.shape)
  have x : Judges _ (Triangle.first (.var 0)) eye := .fst z
  have y : Judges _ (Triangle.second (.var 0)) eye := .fst (.snd z)
  exact .lam (Triangle.shapeTyped _) (appendHeadTyped 1 (.basic .hi) x
    (appendHeadTyped 0 x y (.refl (.basic .lo)) (.snd (.snd z))) (leTop x))

def probe (f : Expr) := Expr.bind .lam (Clipped.shape 2)
  (orderedPair (.two .app (f.wk 0) (.one .fst (.var 0))) (.one .fst (Clipped.next (.var 0))))

theorem probeTyped (hf : Judges Γ f (eye.fn eye)) :
    Judges Γ (probe f) ((Clipped.shape 2).fn B) := by
  have z := Judges.here (Γ:=Γ) (a:=Clipped.shape 2)
  exact .lam (Clipped.shapeTyped _ _) (pairTyped ((hf.wkFn _).applyFn (.fst z))
    (.fst (.fst (.snd z))))

theorem probeBeta (f : Expr) :
    Conv (after Triangle.shape (probe f) includeTriangle) (query f) := by
  have t : Conv (after Triangle.shape (probe (.var 0)) includeTriangle) (query (.var 0)) :=
    ((Derivation.conversion _ _ 64).get (by decide +kernel)).down
  have a := t.subst (replaceAt 0 f)
  rw [sub_after,sub_query,constSub _ (Triangle.shapeTyped .empty),constSub _ (includeTyped .empty)] at a
  change Conv (after Triangle.shape (sub (replaceAt 0 f) (probe (.var 0))) includeTriangle) (query f) at a
  have l : sub (replaceAt 0 f) (probe (.var 0)) = probe f := by
    simp only [probe,sub,orderedPair,sub_wk]
    rfl
  rw [l] at a
  exact a

theorem liftQuery (u : Units Γ) (e : Tests u (Clipped.shape 2))
    (hf : Judges (Γ.lock .flat) f (eye.fn eye)) :
    ∃ z, Judges (Γ.lock .flat) z (Comparison.lift Triangle.shape (query f)) := by
  have a := Triangle.shapeTyped (Γ.lock .flat)
  have b := Clipped.shapeTyped (Γ.lock .flat) 2
  have c := includeTyped (Γ.lock .flat)
  have t := probeTyped hf
  obtain ⟨_,h⟩ := fromTests u b e t
  have m := projectionTyped (Γ.lock .flat)
  have r := Judges.fst h
  have l := a.after r c
  have k := a.post (VTyped _) m
  have p := (a.pre b (BTyped _) c).ap ((b.post (VTyped _) m).applyFn r) t (pathOfFiber h)
  have w := p.conv (.ident (a.fn (BTyped _)) (k.applyFn l) (queryTyped hf))
    (.two ((preBeta _ _ _ _ _).trans ((afterCongr _ (postBeta _ _ _ _) (.refl _)).trans
      ((afterAssoc _ _ _ _ _).trans (postBeta _ _ _ _).symm)))
      ((preBeta _ _ _ _ _).trans (probeBeta _)))
  exact ⟨_, pairFiber (a.fn (VTyped _)) (a.fn (BTyped _)) k (queryTyped hf) l w⟩

theorem fromTriangle (u : Units Γ) (e : Tests u (Clipped.shape 2))
    (hf : Judges (Γ.lock .flat) f (eye.fn eye)) :
    ∃ z, Judges (Γ.lock .flat) z (pathAt f) := by
  have a := Triangle.shapeTyped (Γ.lock .flat)
  have q := queryTyped hf
  obtain ⟨_,v⟩ := liftQuery u e hf
  obtain ⟨_,z⟩ := overCube 2 a (VTyped _) (BTyped _) (projectionTyped _) q
    (Triangle.orderingTyped _) v
  obtain ⟨_,w⟩ := uniformFace 2 (.fst z)
  have p := (actTyped 2 a q).applyFn (Triangle.orderingTyped _)
  exact ⟨_, finishAt hf (pairFacesTyped p z w)⟩

end RSTT.FlatParameters.Probes.Descent
