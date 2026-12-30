import FlatParameters.FamilyNames

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace FamilyPaths
open TotalContraction
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)




open Categories (categoryTyped objectsTyped names)
variable {Γ : Env} {x a b f u r s p d e : Expr} {n : Nat}

/-- Replace the decoding path of r by its composite with p. -/
def along (x a b r p : Expr) :=
  Expr.pack (names x b) (.one .fst r) (concat 1 (x.fn (.univ 0))
    (.two .app (FlatParameters.post x TT.cat TT.objects) (.one .fst r)) a b (.one .snd r) p)

theorem namesAt (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (names x a) (.univ 1) := by
  have t := fiberTyped (hx.fn (categoryTyped Γ)) (hx.fn (.typeU 0))
    (hx.post (categoryTyped Γ) (objectsTyped Γ)) ha
  rw [Nat.max_eq_right hn] at t
  exact t

theorem alongTyped (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hr : Judges Γ r (names x a)) (hp : Judges Γ p (.two .ident a b)) :
    Judges Γ (along x a b r p) (names x b) := by
  have g := hx.post (categoryTyped Γ) (objectsTyped Γ)
  have i := hx.fn (.typeU 0)
  rw [Nat.max_eq_right hn] at i
  exact pairFiber (hx.fn (categoryTyped Γ)) i g hb hr.fst
    (i.concat (g.applyFn hr.fst) ha hb (pathOfFiber hr) hp)

theorem align (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hr : Judges Γ r (names x a)) (hs : Judges Γ s (names x b))
    (hp : Judges Γ p (.two .ident a b)) :
    Judges Γ (evaluate (unique n x b) (along x a b r p) s) (.two .ident (along x a b r p) s) :=
  Test.applyProp (uniqueTyped hn hx hb) (alongTyped hn hx ha hb hr hp) hs

def first (x b : Expr) := Expr.bind .lam (names x b) (.one .fst (.var 0))
theorem firstTyped (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (hb : Judges Γ b (x.fn (.univ 0))) :
    Judges Γ (first x b) ((names x b).fn (x.fn TT.cat)) := by
  have h := Judges.here (Γ:=Γ) (a:=names x b)
  rw [names,wk_fiber] at h
  exact .lam (namesAt hn hx hb) (.fst h)

theorem codes (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hr : Judges Γ r (names x a)) (hs : Judges Γ s (names x b))
    (hp : Judges Γ p (.two .ident a b)) :
    ∃ k, Judges Γ k (.two .ident (.one .fst r) (.one .fst s)) := by
  have e := align hn hx ha hb hr hs hp
  have z := Judges.ap (firstTyped hn hx hb) (alongTyped hn hx ha hb hr hp) hs e
  exact ⟨_,z.conv (Judges.ident (hx.fn (categoryTyped Γ)) hr.fst hs.fst)
    (.two (.trans .beta .fst) .beta)⟩

theorem recover (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hu : Judges Γ u (onTotal x a b f))
    (hr : Judges Γ r (names x a)) (hs : Judges Γ s (names x b)) :
    ∃ p k, Judges Γ p (.two .ident a b) ∧
      Judges Γ k (.two .ident (along x a b r p) s) := by
  obtain ⟨p,t⟩ := paths hn hx ha hb hf hu
  exact ⟨p,_,t,align hn hx ha hb hr hs t⟩

end FamilyPaths
end RSTT.FlatParameters.Derivation
