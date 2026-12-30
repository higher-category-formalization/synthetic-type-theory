import ModalSTT.Structure

/-! Presuppositions of typing judgments. An arbitrary premise theory
must supply the presuppositions of its own declarations. Equations are
over presentations, so there is no type reconstruction from reflexivity. -/
namespace RSTT.ModalSTT

def Presupposes (th : ModalTheory) : Fact Raw → Prop
| .t g _ => Derives th (.c g)
| .m g a _ => Derives th (.t g a)
| .s g d _ => Derives th (.c g) ∧ Derives th (.c d)
| _ => True

def Regular (th : ModalTheory) := ∀ j, th j → Presupposes th j

namespace Derives
variable {th : ModalTheory} (h : Regular th)

include h
theorem regular {j} (d : Derives th j) : Presupposes th j := by
  induction d with
  | hyp v => exact h _ v
  | convS _ e f _ i _ _ _ => exact ⟨convC i.1 e,convC i.2 f⟩
  | convT _ e _ i _ _ => exact convC i e
  | convM _ e f _ i _ _ _ => exact convT i e f
  | id g => exact ⟨g,g⟩
  | terminal g => exact ⟨g,empty⟩
  | compose g _ z => exact ⟨g,z⟩
  | under g d => exact ⟨lock g,lock d⟩
  | key g => exact ⟨g,lock g⟩
  | drop g a => exact ⟨ext g a,g⟩
  | forget g a => exact ⟨ann g a,g⟩
  | pull g => exact g
  | term g d f a => exact pull g d f a
  | var g a => exact pull (ext g a) g (drop g a) a
  | fresh g a =>
    exact pull (lock (ann g a)) (lock g) (under (ann g a) g (forget g a)) a
  | pair g d _ a => exact ⟨g,ext d a⟩
  | bind g d _ a => exact ⟨g,ann d a⟩
  | liftSub g d f a => exact ⟨ext g (pull g d f a),ext d a⟩
  | liftAnn g d f a => exact ⟨ann g (pull (lock g) (lock d) (under g d f) a),ann d a⟩
  | box g => exact g
  | introBox g a => exact box g a
  | includeAt g a => exact ⟨ann g a,ext g (box g a)⟩
  | recBox _ _ c => exact c
  | includeLocked g a =>
    exact ⟨ann g a,ann g (box (lock g) (convT a (lockTwice g).symm (refl _)))⟩
  | recLocked _ _ c => exact c
  | pi g => exact g
  | lam g a c => exact pi g a c
  | app _ _ c => exact c
  | modalPi g => exact g
  | modalLam g a c => exact modalPi g a c
  | modalOpen _ _ c => exact c
  | one g => exact g
  | star g => exact one g
  | sigma g => exact g
  | graph g a => exact ⟨g,ext g a⟩
  | pack g a c => exact sigma g a c
  | fst _ a => exact a
  | snd g a c z => exact pull g (ext g a) (graph g a (fst g a c z)) c
  | path g => exact g
  | reflAt g a x => exact path g a x x
  | center g a x => exact ⟨g,based g a x⟩
  | endPath g a x => exact ⟨g,based g a x⟩
  | indPath _ _ _ c => exact c
  | shiftPath g d f a x => exact ⟨based g (pull g d f a) (term g d f a x),based d a x⟩
  | _ => trivial

theorem typeOf {g a x} (d : Derives th (.m g a x)) : Derives th (.t g a) := regular h d

theorem context {g a} (d : Derives th (.t g a)) : Derives th (.c g) := regular h d

theorem ends {g d f} (s : Derives th (.s g d f)) :
    Derives th (.c g) ∧ Derives th (.c d) := regular h s

end Derives
end RSTT.ModalSTT
