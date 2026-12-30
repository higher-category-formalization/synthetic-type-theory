import FlatParameters.Diagram38ProjectedEnds
import FlatParameters.Diagram38Post

/-! Restrict the specified flat classification map at the ordinary
endpoints A and B, retaining their identity witnesses in both fibers. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
variable {Γ : Env} {a b c f g h p q : Expr} {i j k : Nat}

open Interval (X xTyped)

def Hom (a b : Expr) := fiber TT.cat.power eval (pair a b)
def overConstants (a b : Expr) := fiber TT.cat.power extended (Fibers.pair X (fixed a) (fixed b))
def diagrams (a b : Expr) := Fibers.arrows X (fixed a) (fixed b)

theorem sub_fixed (s : Sub) (a : Expr) : sub s (fixed a) = fixed (sub s a) := by
  rw [fixed,sub,constSub _ (Interval.constantTyped (Categories.categoryTyped .empty))]; rfl
theorem sub_Hom (s : Sub) (a b : Expr) :
    sub s (Hom a b) = Hom (sub s a) (sub s b) := by
  rw [Hom,sub_fiber,constSub _ (powerTyped .empty),constSub _ (evalTyped .empty),
    pair,sub,constSub _ (endpointsTyped .empty)]; rfl
theorem sub_diagrams (s : Sub) (a b : Expr) :
    sub s (diagrams a b) = diagrams (sub s a) (sub s b) := by
  rw [diagrams,Fibers.sub_arrows,constSub _ (xTyped .empty),sub_fixed,sub_fixed]; rfl

section
variable (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
include ha hb

theorem homTyped : Judges Γ (Hom a b) (.univ 1) :=
  fiberTyped (powerTyped Γ) (endpointsTyped Γ) (evalTyped Γ) (pairTyped ha hb)

theorem overConstantsTyped : Judges Γ (overConstants a b) (.univ 1) :=
  fiberTyped (powerTyped Γ) (Fibers.endsTyped (xTyped Γ)) (extendedTyped Γ)
    (Fibers.pairTyped (xTyped Γ) (fixedTyped ha) (fixedTyped hb))

theorem diagramsTyped : Judges Γ (diagrams a b) (.univ 1) :=
  Fibers.arrowsTyped (xTyped Γ) (fixedTyped ha) (fixedTyped hb)

theorem onConstants : ∃ t, Judges Γ t (equivType (Hom a b) (overConstants a b)) := by
  have x := xTyped Γ
  have y := pairTyped ha hb
  have z := Fibers.pairTyped x (fixedTyped ha) (fixedTyped hb)
  have u := (pairConstTyped Γ).applyFn y
  have r := (Judges.refl z).conv (.ident (Fibers.endsTyped x) u z)
    (.two (pairConstBeta a b).symm (.refl _))
  obtain ⟨_,e⟩ := pairConstEquiv Γ
  exact ⟨_,Fibers.postAlong (powerTyped Γ) (endpointsTyped Γ) (Fibers.endsTyped x)
    (evalTyped Γ) (pairConstTyped Γ) e y z r⟩

end

theorem restrict (ht : Judges Γ p statement) (ha : Judges (Γ.lock flat) a TT.cat)
    (hb : Judges (Γ.lock flat) b TT.cat) :
    ∃ t, Judges Γ t (equivType (.one .flat (Hom a b)) (.one .flat (diagrams a b))) := by
  let Δ := Γ.lock flat
  have x := xTyped Δ
  have z := Fibers.pairTyped x (fixedTyped ha) (fixedTyped hb)
  obtain ⟨_,e⟩ := onConstants ha hb
  have h := homTyped ha hb
  have k := overConstantsTyped ha hb
  have l := FlatEquiv.mapTyped h k e
  have r := Fibers.boxed (powerTyped Δ) (targetTyped x) (Fibers.endsTyped x)
    (extendedTyped Δ) (Fibers.qTyped x) (frameTyped Δ) (commutes Δ) ht z
  exact ⟨_,Equiv.composeTyped (.flat h) (.flat k) (.flat (diagramsTyped ha hb)) l r⟩

theorem hom (ht : Judges Γ p (Reverse.conclusion X))
    (ha : Judges (Γ.lock flat) a TT.cat) (hb : Judges (Γ.lock flat) b TT.cat) :
    ∃ t, Judges Γ t (equivType (.one .flat (Hom a b))
      (.one .flat (Fibers.arrows X (fixed a) (fixed b)))) := by
  obtain ⟨_,e⟩ := projected ht
  exact restrict e ha hb

end RSTT.FlatParameters.Derivation.Diagram38.Projection
