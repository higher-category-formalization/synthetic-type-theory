import FlatParameters.NamedUnpack

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}
open Diagram38.Change (move moveTyped moveRefl moveCongr sub_move recordPath)
open Diagram38 (targetTyped recordOf dataOf sourceTyped destTyped arrowTyped)

def triple (u v h : Expr) := R X (D u) (D v) h

theorem sub_triple (s : Sub) (u v h : Expr) :
    sub s (triple u v h) = triple (sub s u) (sub s v) (sub s h) := by
  simp only [triple,Diagram38.sub_R,sub_D,constSub _ (xTyped .empty)]

theorem dEta (u : Expr) : Conv (.bind .lam X (Display.eval (D u))) (D u) := by
  have p := postBeta X TT.cat TT.objects u
  apply Conv.trans _ p.symm
  apply Conv.trans (.bind (.refl X) (.two (convWk p) (.refl _)))
  exact .bind (.refl _) (MarkedRows.bodyBeta _ _)
theorem srcBeta (u v h : Expr) : Conv (Diagram38.source X (triple u v h)) (D u) :=
  .trans (.bind (.refl _) (.trans (.one (SingletonMap.evalRecord X (D u) (D v) h)) .fst)) (dEta _)
theorem dstBeta (u v h : Expr) : Conv (dest X (triple u v h)) (D v) :=
  .trans (.bind (.refl _) (.trans (.one (.one (SingletonMap.evalRecord X (D u) (D v) h)))
    (.trans (.one .snd) .fst))) (dEta _)
theorem arrBeta (u v h : Expr) :
    Conv (arrow X (triple u v h)) (.bind .lam X (Display.eval h)) :=
  .bind (.refl _) (.trans (.one (.one (SingletonMap.evalRecord X (D u) (D v) h)))
    (.trans (.one .snd) .snd))

structure Issued (r u v h : Expr) : Prop where
  edge : Conv (.one .fst r) (triple u v h)
  left : Conv (.one .fst (src r)) u
  right : Conv (.one .fst (dst r)) v
  first : Conv (.one .snd (src r)) (.one .refl (D u))
  last : Conv (.one .snd (dst r)) (.one .refl (D v))

theorem newName (hu : Judges Γ u Y) (ha : Judges Γ a (X.fn (.univ 0))) (p : Conv a (D u)) :
    Judges Γ (.pack (Categories.names X a) u (.one .refl (D u))) (Categories.names X a) :=
  pairFiber (yTyped Γ) ((xTyped Γ).fn (.typeU 0)) (oTyped Γ) ha hu
    ((Judges.refl (dTyped hu)).conv (.ident ((xTyped Γ).fn (.typeU 0)) (dTyped hu) ha)
      (.two (.refl _) p.symm))

theorem issue (hu : Judges Γ u Y) (hv : Judges Γ v Y) (hh : Judges Γ h (M u v)) :
    ∃ r, Judges Γ r W ∧ Issued r u v h := by
  have x := xTyped Γ
  have t := RTyped x (dTyped hu) (dTyped hv) hh
  have a := Diagram38.sourceTyped x t
  have b := destTyped x t
  have f := arrowTyped x t
  have l := newName hu a (srcBeta u v h)
  have k := newName hv b (dstBeta u v h)
  obtain ⟨_,m⟩ := SingletonMap.named a b f l k
  refine ⟨_,Diagram38.packTyped x t (MarkedNames.packTyped (by decide) x a b f l k m),
    .fst,?_,?_,?_,?_⟩
  · exact .trans (.one (.trans (.one .snd) .fst)) .fst
  · exact .trans (.one (.trans (.one (.trans (.one .snd) .snd)) .fst)) .fst
  · exact .trans (.one (.trans (.one .snd) .fst)) .snd
  · exact .trans (.one (.trans (.one (.trans (.one .snd) .snd)) .fst)) .snd

end RSTT.FlatParameters.Derivation.NamedArrows
