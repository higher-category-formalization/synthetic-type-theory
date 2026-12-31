import FlatParameters.TriangleAssemblyModel

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}
variable {i j o z : Expr}

def transfer (x a w v c g m n r : Expr) :=
  GlueSquares.changed (Product x) (pull x a) w (B₀ x a w v) (pulled x c)
    (step x a w v g) m n r

def restrict (x a w v c g z o : Expr) :=
  GlueSquares.sourceMove (base x) (back x (pull x a)) (model x a w v c g) z a o

def origin (Γ : Env) (x a w v c g d : Expr) : Prop :=
  ∃ r m n z o,
    Judges Γ r (.two .ident (output (Product x) (pull x a) w) (B₁ x a w v c g)) ∧
    Judges Γ (transfer x a w v c g m n r)
      (maps (Triangle39.square x) (pull x a) (B₁ x a w v c g)) ∧
    Conv (.one .fst z) (back x (.one .fst (transfer x a w v c g m n r))) ∧
    Judges Γ z (maps (base x) (back x (pull x a)) (model x a w v c g)) ∧
    Judges Γ o (.two .ident (back x (pull x a)) a) ∧ d = restrict x a w v c g z o

theorem lowerEquiv (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1)) (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hw : Judges (Γ.lock .flat) w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges (Γ.lock .flat) v (coherent (Product x) (bottom x a w)))
    (ht : Judges Γ t (four (Product x) (bottom x a w))) :
    ∃ r, Judges Γ r (onTotal (Product x) (bottom x a w) (B₀ x a w v) (H x a w v)) := by
  have b := (axes hx ha hw).1
  rw [← outputEq]
  exact (Glue36.Applied.equivalence hl a4 a5 a6 hx b ht hv).2.2.1

theorem assemble (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1)) (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hw : Judges (Γ.lock .flat) w (coherent (Triangle39.square x) (pull x a)))
    (hv : Judges (Γ.lock .flat) v (coherent (Product x) (bottom x a w)))
    (hu : Judges Γ u (four (Triangle39.square x) (pull x a)))
    (ht : Judges Γ t (four (Product x) (bottom x a w)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hg : Judges Γ g (Map x (A₁ x a w v) c))
    (hk : Judges Γ k (Map (Product x) (top x a w) (pulled x c)))
    (hj : Judges Γ j (onTotal (Product x) (top x a w) (pulled x c) k))
    (hp : Judges Γ p (agreement x a w v g k)) :
    ∃ d, origin Γ x a w v c g d ∧ Judges Γ d (maps (base x) a (model x a w v c g)) := by
  have x₀ := hx.fromLock
  have a₀ := ha.fromLock
  obtain ⟨_,_,_,b,h⟩ := row x₀ a₀ hw.fromLock hv.fromLock
  have s := (forms x₀ a₀ hw.fromLock hv.fromLock hc hg).1
  obtain ⟨_,i⟩ := lowerEquiv hl a4 a5 a6 hx ha hw hv ht
  obtain ⟨o,bk⟩ := Triangle39.recovered x₀ a₀
  obtain ⟨r,m,n,z,r₁,m₁,n₁,z₁,d⟩ := GlueSquares.restriction hl a4 a5 a6
    (productTyped hx) (pullTyped hx ha) hu hw b (pulledTyped x₀ hc) s h hk i hj hp
    (baseTyped x₀) (Triangle39.restrictTyped x₀) a₀ bk
  exact ⟨_,⟨r,m,n,z,o,r₁,m₁,n₁,z₁,bk,rfl⟩,d⟩

end RSTT.FlatParameters.Derivation.TriangleAssembly
