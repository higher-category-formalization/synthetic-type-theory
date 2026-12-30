import FlatParameters.UnaryReflection
import FlatParameters.IntervalSorting

/-! For a flat pair q on a simplex, precompose with any flat
cubical parameterization. A7 supplies a lift, A8 supplies one
uniform comparison face after the given parameterization. -/

namespace RSTT.FlatParameters.Probes
open TT LICS.Mode Transpose Detection.Assembly
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

theorem actionCongr (n : Nat) (x : Expr) {f g : Expr} (h : Conv f g) :
    Conv (act n x f) (act n x g) := by
  induction n generalizing x f g with
  | zero => exact h
  | succ n ih =>
    exact ih x.power (.bind (.refl _) (.bind (.refl _) (.two (convWk (convWk h)) (.refl _))))

theorem actionAfter (n : Nat) (x y k f : Expr) :
    Conv (act n x (after x k f)) (after (cubes n x) (act n y k) (act n x f)) := by
  induction n generalizing x y k f with
  | zero => exact .refl _
  | succ n ih =>
    exact (actionCongr n x.power (powAfter x y k f)).trans
      (ih x.power y.power (powMap y k) (powMap x f))

def substitute (n : Nat) (x a t : Expr) := Expr.bind .lam (x.fn a)
  (.two .app (act n (x.wk 0) (.var 0)) (t.wk 0))

theorem substituteBeta (n : Nat) (x a t f : Expr) :
    Conv (.two .app (substitute n x a t) f) (.two .app (act n x f) t) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub,sub_act,sub_replace,Expr.sub_wk,sub_replace,sub_replace,Expr.sub_wk]
  exact .refl _

variable {Γ : Env} {x a b t q k z : Expr}

theorem substituteTyped (n : Nat) (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (.univ 0))
    (ht : Judges Γ t (cubes n x)) :
    Judges Γ (substitute n x a t) ((x.fn a).fn (cubes n a)) := by
  let d := x.fn a
  have v := Judges.here (Γ:=Γ) (a:=x.fn a)
  rw [wk_fn] at v
  have w := ht.wk d
  rw [wk_cubes] at w
  rw [Expr.fn, wk_cubes]
  exact .lam (hx.fn ha) ((actTyped n (hx.wk d) v).applyFn w)

theorem overCube (n : Nat) (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (.univ 0))
    (hb : Judges Γ b (.univ 0)) (hk : Judges Γ k (a.fn b))
    (hq : Judges Γ q (x.fn b)) (ht : Judges Γ t (cubes n x))
    (hz : Judges Γ z (fiber (x.fn a) (post x a k) q)) :
    ∃ w, Judges Γ w (fiber (cubes n a) (act n a k) (.two .app (act n x q) t)) := by
  have u := Judges.fst hz
  have l := (hx.post ha hk).applyFn u
  have h := (substituteTyped n hx hb ht).ap l hq (pathOfFiber hz)
  have r := (actTyped n hx u).applyFn ht
  have f := actTyped n ha hk
  have d := (actTyped n hx hq).applyFn ht
  have p := h.conv (.ident (cubesTyped n hb) (f.applyFn r) d)
    (.two ((substituteBeta _ _ _ _ _).trans
      ((Conv.two ((actionCongr n x (postBeta _ _ _ _)).trans
        (actionAfter n x a k (.one .fst z))) (.refl _)).trans (afterBeta _ _ _ _)))
      (substituteBeta _ _ _ _ _))
  exact ⟨_, pairFiber (cubesTyped n ha) (cubesTyped n hb) f d r p⟩

namespace Comparison

/-- A lift of the cube to comparable pairs and a truncated choice
of a face for the *entire* lifted cube. -/
def Uniformly (Γ : Env) (n : Nat) (q : Expr) :=
  ∃ z w, Judges (Γ.lock flat) z (fiber (cubes n V) (act n V π) q) ∧
    Judges (Γ.lock flat) w (uniform n (.one .fst z))

theorem throughSimplex (r : Units Γ) (hx : Judges (Γ.lock flat) x (.univ 0))
    (e : Tests r x) (hq : Judges (Γ.lock flat) q (x.fn B))
    (n : Nat) (ht : Judges (Γ.lock flat) t (cubes n x)) :
    Uniformly Γ n (.two .app (act n x q) t) := by
  obtain ⟨v,hv⟩ := fromTests r hx e hq
  obtain ⟨z,hz⟩ := overCube n hx (VTyped _) (BTyped _) (projectionTyped _) hq ht hv
  obtain ⟨w,hw⟩ := uniformFace n (.fst hz)
  exact ⟨z,w,hz,hw⟩

theorem sortedSquare (r : Units Γ) (e : Tests r Triangle.shape)
    (hq : Judges (Γ.lock flat) q (Triangle.shape.fn B)) :
    Uniformly Γ 2 (.two .app (act 2 Triangle.shape q) Triangle.ordering) :=
  throughSimplex r (Triangle.shapeTyped _) e hq 2 (Triangle.orderingTyped _)

theorem onLine (r : Units Γ) (e : Tests r Detection.I)
    (hq : Judges (Γ.lock flat) q (Detection.I.fn B)) : Uniformly Γ 1 q := by
  obtain ⟨z,hz⟩ := fromTests r (.basic .interval) e hq
  obtain ⟨w,hw⟩ := uniformFace 1 (.fst hz)
  exact ⟨z,w,hz,hw⟩

end Comparison
end RSTT.FlatParameters.Probes
