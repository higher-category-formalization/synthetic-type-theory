import FlatParameters.Triangle39Coordinate
import FlatParameters.CocartPull

/-! Extend an arbitrary family along the join retraction, and restrict along the ordered subobject. Both operations preserve all four tests. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
def base (x : Expr) := Products.pairOf x shape
def square (x : Expr) := Product (Product x)
def point (x u t : Expr) := Expr.pack (base x) u t
def grid (x u i j : Expr) := Expr.pack (square x) (.pack (Product x) u i) j
def inclusion (x z : Expr) := grid x (.one .fst z)
  (first (.one .snd z)) (second (.one .snd z))
def collapse (x z : Expr) := point x (.one .fst (.one .fst z))
  (coordinates (.one .snd (.one .fst z)) (.one .snd z))
def restrict (x : Expr) := Expr.bind .lam (base x) (inclusion (x.wk 0) (.var 0))
def retract (x : Expr) := Expr.bind .lam (square x) (collapse (x.wk 0) (.var 0))
def pull (x a : Expr) := after (square x) a (retract x)
def back (x b : Expr) := after (base x) b (restrict x)
def retractSquare (x u i j : Expr) := Expr.two .app (retract x) (grid x u i j)
theorem sub_base (s : Sub) (x : Expr) : sub s (base x) = base (sub s x) := by
  rw [base,Products.sub_pairOf]
  rfl
theorem sub_square (s : Sub) (x : Expr) : sub s (square x) = square (sub s x) := by
  rw [square,sub_Product,sub_Product]
  rfl
theorem sub_point (s : Sub) (x u t : Expr) :
    sub s (point x u t) = point (sub s x) (sub s u) (sub s t) := by
  rw [point,sub,sub_base]; rfl
theorem sub_grid (s : Sub) (x u i j : Expr) :
    sub s (grid x u i j) = grid (sub s x) (sub s u) (sub s i) (sub s j) := by
  rw [grid,sub,sub_square,sub,sub_Product]; rfl
theorem sub_inclusion (s : Sub) (x z : Expr) :
    sub s (inclusion x z) = inclusion (sub s x) (sub s z) := by
  simp only [inclusion,sub_grid,first,second,sub]
theorem sub_collapse (s : Sub) (x z : Expr) :
    sub s (collapse x z) = collapse (sub s x) (sub s z) := by
  simp only [collapse,sub_point,coordinates,evaluate,sub,constSub _ (joinPairTyped .empty)]
theorem sub_restrict (s : Sub) (x : Expr) : sub s (restrict x) = restrict (sub s x) := by
  simp only [restrict,sub,sub_base,sub_inclusion,sub_wk]; rfl
theorem sub_retract (s : Sub) (x : Expr) : sub s (retract x) = retract (sub s x) := by
  simp only [retract,sub,sub_square,sub_collapse,sub_wk]; rfl
theorem sub_pull (s : Sub) (x a : Expr) : sub s (pull x a) = pull (sub s x) (sub s a) := by
  rw [pull,sub_after,sub_square,sub_retract]; rfl
theorem sub_back (s : Sub) (x b : Expr) : sub s (back x b) = back (sub s x) (sub s b) := by
  rw [back,sub_after,sub_base,sub_restrict]; rfl
theorem wkBase (x : Expr) : (base x).wk 0 = base (x.wk 0) := by
  simp only [wk_subst,sub_base]
theorem wkSquare (x : Expr) : (square x).wk 0 = square (x.wk 0) := by
  simp only [wk_subst,sub_square]

theorem restrictBeta (x z : Expr) :
    Conv (.two .app (restrict x) z) (inclusion x z) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_inclusion,sub_replace,Expr.sub_wk]
  exact .refl _
theorem retractBeta (x z : Expr) :
    Conv (.two .app (retract x) z) (collapse x z) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_collapse,sub_replace,Expr.sub_wk]
  exact .refl _
theorem gridBeta (x u i j : Expr) :
    Conv (retractSquare x u i j) (point x u (coordinates i j)) :=
  .trans (retractBeta _ _)
    (.pack (.refl _) (.trans (.one .fst) .fst)
      (.two (.two (.refl _) (.trans (.one .fst) .snd)) .snd))
theorem pullBeta (x a u i j : Expr) :
    Conv (.two .app (pull x a) (grid x u i j)) (.two .app a (retractSquare x u i j)) :=
  afterBeta _ _ _ _

variable (hx : Judges Γ x (.univ 1))
include hx
theorem baseTyped : Judges Γ (base x) (.univ 1) :=
  Products.pairTyped hx (shapeTyped Γ)
theorem squareTyped : Judges Γ (square x) (.univ 1) := productTyped (productTyped hx)
theorem pointTyped (hu : Judges Γ u x) (ht : Judges Γ t shape) :
    Judges Γ (point x u t) (base x) :=
  Cocart.putTyped hx (shapeTyped Γ) hu ht
theorem gridTyped (hu : Judges Γ u x) (hi : Judges Γ i I) (hj : Judges Γ j I) :
    Judges Γ (grid x u i j) (square x) :=
  Cocart.putTyped (productTyped hx) (.basic .interval)
    (Cocart.putTyped hx (.basic .interval) hu hi) hj
theorem inclusionTyped (hz : Judges Γ z (base x)) :
    Judges Γ (inclusion x z) (square x) :=
  gridTyped hx hz.fst hz.snd.fst hz.snd.snd.fst
theorem collapseTyped (hz : Judges Γ z (square x)) :
    Judges Γ (collapse x z) (base x) :=
  pointTyped hx hz.fst.fst (coordinatesTyped hz.fst.snd hz.snd)
theorem restrictTyped : Judges Γ (restrict x) ((base x).fn (square x)) := by
  have h := Judges.here (Γ:=Γ) (a:=base x)
  rw [wkBase] at h
  rw [Expr.fn,wkSquare]
  exact .lam (baseTyped hx) (inclusionTyped (hx.wk _) h)
theorem retractTyped : Judges Γ (retract x) ((square x).fn (base x)) := by
  have h := Judges.here (Γ:=Γ) (a:=square x)
  rw [wkSquare] at h
  rw [Expr.fn,wkBase]
  exact .lam (squareTyped hx) (collapseTyped (hx.wk _) h)
theorem pullTyped (ha : Judges Γ a ((base x).fn (.univ 0))) :
    Judges Γ (pull x a) ((square x).fn (.univ 0)) :=
  (squareTyped hx).after ha (retractTyped hx)
theorem backTyped (hb : Judges Γ b ((square x).fn (.univ 0))) :
    Judges Γ (back x b) ((base x).fn (.univ 0)) :=
  (baseTyped hx).after hb (restrictTyped hx)
theorem pullFour (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hp : Judges Γ p (Categories.four (base x) a)) :
    ∃ v, Judges Γ v (Categories.four (square x) (pull x a)) :=
  MarkedRows.reindexFour (baseTyped hx) (squareTyped hx) ha (retractTyped hx)
    (pullTyped hx ha) (.refl _) hp
theorem backFour (hb : Judges Γ b ((square x).fn (.univ 0)))
    (hp : Judges Γ p (Categories.four (square x) b)) :
    ∃ v, Judges Γ v (Categories.four (base x) (back x b)) :=
  MarkedRows.reindexFour (squareTyped hx) (baseTyped hx) hb (restrictTyped hx)
    (backTyped hx hb) (.refl _) hp

end RSTT.FlatParameters.Derivation.Triangle39
