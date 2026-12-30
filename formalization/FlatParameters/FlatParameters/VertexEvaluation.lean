import FlatParameters.UnaryOrigin
import FlatParameters.WalkingAssemble

/-! Ordinary evaluation of a curried cube in an arbitrary context.
An equation between cubes gives equations at any ordinary point,
including points that cannot be put under a flat lock. -/

namespace RSTT.FlatParameters.Probes.Points
open TT Transpose Detection.Assembly
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

def value : List Expr → Expr → Expr
| [], q => q
| i::is, q => value is (.two .app q i)

def Point (Γ : Env) (p : List Expr) : Prop :=
  ∀ i ∈ p, Judges Γ i Detection.I

variable {Γ Δ : Env} {p : List Expr} {x y f g q r z : Expr}

theorem Point.tail {i} (h : Point Γ (i :: p)) : Point Γ p :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem Point.head {i} (h : Point Γ (i :: p)) : Judges Γ i Detection.I :=
  h _ (List.mem_cons_self ..)

theorem Point.wk (h : Point Γ p) (w : Expr) :
    Point (Γ.bind w) (p.map (Expr.wk 0)) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact (h i hi).wk w

theorem value_sub (s : Sub) (p : List Expr) (q : Expr) :
    sub s (value p q) = value (p.map (sub s)) (sub s q) := by
  induction p generalizing q with
  | nil => rfl
  | cons i is ih => rw [value,ih,sub,List.map_cons,value]

theorem value_wk (p : List Expr) (q : Expr) :
    (value p q).wk 0 = value (p.map (Expr.wk 0)) (q.wk 0) := by
  induction p generalizing q with
  | nil => rfl
  | cons i is ih => rw [value,ih,Expr.wk,List.map_cons,value]

theorem valuesCongr (p : List Expr) (e : Conv q r) : Conv (value p q) (value p r) := by
  induction p generalizing q r with
  | nil => exact e
  | cons i is ih => exact ih (.two e (.refl i))

theorem valueTyped (hp : Point Γ p) (hq : Judges Γ q (cubes p.length x)) :
    Judges Γ (value p q) x := by
  induction p generalizing q with
  | nil => exact hq
  | cons i is ih =>
    rw [List.length_cons,cubes_succ] at hq
    exact ih hp.tail (hq.applyFn hp.head)

theorem actValue (p : List Expr) (x f q : Expr) :
    Conv (value p (.two .app (act p.length x f) q)) (.two .app f (value p q)) := by
  induction p generalizing q with
  | nil => exact .refl _
  | cons i is ih =>
    rw [List.length_cons,act_succ,value,value]
    exact (valuesCongr is ((Conv.two (powBeta _ _ _) (.refl _)).trans
      (afterBeta _ _ _ _))).trans (ih (.two .app q i))

theorem valueEq (hp : Point Γ p) (hx : Judges Γ x (.univ 0))
    (hq : Judges Γ q (cubes p.length x)) (hr : Judges Γ r (cubes p.length x))
    (hz : Judges Γ z (.two .ident q r)) :
    ∃ u, Judges Γ u (.two .ident (value p q) (value p r)) := by
  induction p generalizing q r z with
  | nil => exact ⟨_, hz⟩
  | cons i is ih =>
    rw [List.length_cons,cubes_succ] at hq hr
    have v := Walking.applyPathTyped (cubesTyped is.length hx) hq hr hz hp.head
    exact ih hp.tail (hq.applyFn hp.head) (hr.applyFn hp.head) v

theorem over (hp : Point Γ p) (hx : Judges Γ x (.univ 0))
    (hy : Judges Γ y (.univ 0)) (hf : Judges Γ f (x.fn y))
    (hq : Judges Γ q (cubes p.length y))
    (hz : Judges Γ z (fiber (cubes p.length x) (act p.length x f) q)) :
    ∃ u, Judges Γ u
      (.two .ident (.two .app f (value p (.one .fst z))) (value p q)) := by
  have h := (actTyped p.length hx hf).applyFn (.fst hz)
  obtain ⟨t,ht⟩ := valueEq hp hy h hq (pathOfFiber hz)
  exact ⟨_, ht.conv (.ident hy (hf.applyFn (valueTyped hp (.fst hz))) (valueTyped hp hq))
    (.two (actValue _ _ _ _) (.refl _))⟩

end RSTT.FlatParameters.Probes.Points
