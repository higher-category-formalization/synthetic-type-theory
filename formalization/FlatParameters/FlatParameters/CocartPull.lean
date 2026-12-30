import FlatParameters.CocartRestriction

namespace RSTT.FlatParameters.Cocart
open TT Products Transpose LICS.Mode
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000
variable {Γ : Env} {a b e x y z p h f u : Expr} {i j k : Nat}

def put (a b p q : Expr) := Expr.pack (pairOf a b) p q
theorem putTyped {q : Expr} (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hp : Judges Γ p a) (hq : Judges Γ q b) :
    Judges Γ (put a b p q) (pairOf a b) := by
  refine .pack (pairTyped ha hb) hp ?_
  rw [Expr.sub_wk]; exact hq

def family (x f : Expr) := after x TT.objects f
def fromCode (x f : Expr) :=
  let h := family x f
  let c := Categories.decodeConditions
  let d := Expr.one .snd (.one .snd c)
  let t := put (Categories.inner x h) (Categories.coherent x h)
    (restrict 2 x f (.one .fst d)) (restrict 1 x f (.one .snd d))
  let w := put (Categories.pointRezk x h) (Categories.diagrams x h)
    (restrict 0 x f (.one .fst (.one .snd c))) t
  put (Categories.pointSimp x h) (Categories.dataOf x h) (restrict 0 x f (.one .fst c)) w

def read (x f : Expr) :=
  let h := family x f
  Expr.two .app (.one .fst (upgrade x h))
    (.two .app (.one .fst (Triangle.upgrade x h)) (fromCode x f))

section
variable (hx : Judges Γ x U) (hf : Judges Γ f (Categories.maps x))
include hx hf
theorem familyTyped : Judges Γ (family x f) (Space.base x) :=
  hx.after (Categories.objectsTyped Γ) hf
theorem fromCodeTyped : Judges Γ (fromCode x f) (Categories.four x (family x f)) := by
  have hh := familyTyped hx hf
  have a := Categories.categoryTyped Γ
  have b := Categories.objectsTyped Γ
  have s := restrictTyped 0 hx a hf b (Categories.simplicialTyped _) (Categories.decoderSimp _)
  have r := restrictTyped 0 hx a hf b (Categories.rezkTyped _) (Categories.decoderRezk _)
  have v := restrictTyped 2 hx a hf b (Categories.squareTyped _) (Categories.decoderInner _)
  have w := restrictTyped 1 hx a hf b (Categories.liftsTyped _) (Categories.decoderCoherent _)
  have k := putTyped (Categories.innerTyped hx hh) (Categories.coherentTyped hx hh) v w
  have d := putTyped (Categories.pointRezkTyped hx hh) (Categories.diagramsTyped hx hh) r k
  exact putTyped (Categories.pointSimpTyped hx hh) (Categories.dataTyped hx hh) s d

theorem readTyped : Judges Γ (read x f) (conditions x (family x f)) := by
  have hh := familyTyped hx hf
  have t := (Judges.fst (Triangle.upgradeTyped hx hh)).applyFn (fromCodeTyped hx hf)
  exact (Judges.fst (upgradeTyped hx hh)).applyFn t
end

end RSTT.FlatParameters.Cocart
