import FlatParameters.ComparisonValues
import FlatParameters.ClippedCube

/-! A test on the simplex reads an arbitrary interval cube on
selected coordinates and pairs it with the inserted coordinate. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Threshold Points Comparison Transpose
set_option maxRecDepth 23000
set_option maxHeartbeats 3100000

variable {Γ : Env} {f z : Expr} {n : Nat} {s : Fin n → Expr}

def read (z : Expr) (i : Fin n) := Expr.two .app (Clipped.proj n i) z
def entry (d : List (Fin n)) (j : Fin n) (f z : Expr) :=
  orderedPair (value (d.map (read z)) f) (read z j)
def test (d : List (Fin n)) (j : Fin n) (f : Expr) :=
  Expr.bind .lam (Clipped.shape n) (entry d j (f.wk 0) (.var 0))

theorem readOn (hz : Judges Γ z (Clipped.shape n)) (i : Fin n) :
    Judges Γ (read z i) eye := (Clipped.projTyped Γ n i).applyFn hz

theorem testTyped (d : List (Fin n)) (j : Fin n) (hf : Judges Γ f (cubes d.length eye)) :
    Judges Γ (test d j f) ((Clipped.shape n).fn B) := by
  have t := Judges.here (Γ:=Γ) (a:=Clipped.shape n)
  rw [Clipped.shape,Clipped.wk_sectionType] at t
  have k := hf.wk (Clipped.shape n)
  rw [Detection.Assembly.wk_cubes] at k
  exact .lam (Clipped.shapeTyped Γ n)
    (pairTyped (readTyped (readOn t) d k) (readOn t j))

theorem testBeta (d : List (Fin n)) (j : Fin n) (f z : Expr) :
    Conv (.two .app (test d j f) z) (entry d j f z) := by
  apply Conv.trans .beta
  have h (i : Fin n) : sub (replaceAt 0 z) (read (.var 0) i) = read z i := by
    rw [read,sub,constSub _ (Clipped.projTyped .empty n i)]
    rfl
  have a : sub (replaceAt 0 z) ∘ (read (.var 0) : Fin n → Expr) = read z := funext h
  rw [← sub_replace, entry, orderedPair, sub, value_sub,List.map_map,a,h,
    sub_replace (f.wk 0),Expr.sub_wk,constSub _ (BTyped .empty)]
  exact .refl _

theorem evaluateTest (d : List (Fin n)) (j : Fin n) (hf : Judges Γ f (cubes d.length eye))
    (hs : Point Γ (List.ofFn s)) (hz : Judges Γ z (Clipped.shape n))
    (hp : ∀ i, Equal Γ (read z i) (s i)) :
    Equal Γ (.two .app (test d j f) z) (orderedPair (value (d.map s) f) (s j)) := by
  have h := readOn hz
  have v := readTyped h d hf
  have w := readTyped (pointAt hs) d hf
  obtain ⟨_,p⟩ := pairEqual v (h j) w (pointAt hs j)
    (alongList d h (pointAt hs) hp hf hf ⟨_,.refl hf⟩) (hp j)
  exact ⟨_, p.conv (.ident (BTyped Γ) ((testTyped d j hf).applyFn hz)
    (pairTyped w (pointAt hs j))) (.two (testBeta d j f z).symm (.refl _))⟩

end RSTT.FlatParameters.Probes.Descent
