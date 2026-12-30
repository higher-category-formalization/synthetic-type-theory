import ModalSTT.Syntax

/-!
Failure of the missing inverse equation in the original explicit calculus.
We use a congruence invariant, independent of the geometric semantics.
A context has either no extra bit (false) or one bit (true).
Maps are constant zero (false) or preserve that bit (true).
All types and all terms have label false. The syntax for based paths
allows the context to acquire a bit, and the center to set it to zero.
-/
namespace RSTT.ModalSTT.NoInverse
noncomputable section

def label : Op → List Bool → Bool
  | .based, _ => true
  | .lock, g :: _ | .ext, g :: _ | .ann, g :: _ | .id, g :: _
  | .key, g :: _ | .drop, g :: _ | .forget, g :: _
  | .includeAt, g :: _ | .includeLocked, g :: _ | .graph, g :: _ => g
  | .under, _ :: _ :: f :: _ | .pair, _ :: _ :: f :: _ | .bind, _ :: _ :: f :: _
  | .liftSub, _ :: _ :: f :: _ | .liftAnn, _ :: _ :: f :: _ => f
  | .compose, _ :: _ :: _ :: f :: k :: _ => f && k
  | _, _ => false

def bit := Raw.fold (fun _ => false) label

def Valid : Fact Raw → Prop
  | .c _ => True
  | .t _ a => bit a = false
  | .m _ _ x => bit x = false
  | .s g d f => bit f = true → bit g = true ∧ bit d = true
  | .eq x y => bit x = bit y

theorem congr (o : Op) (l r : List Raw) {x y} (h : bit x = bit y) :
    bit (.call o (l ++ x :: r)) = bit (.call o (l ++ y :: r)) := by
  simp only [bit,Raw.fold_call,List.map_append,List.map_cons]
  unfold bit at h
  rw [h]

set_option maxHeartbeats 1900000 in
theorem invariant {th : ModalTheory} (h : ∀ j, th j → Valid j)
    {j} (d : Derives th j) : Valid j := by
  induction d
  case hyp h' => exact h _ h'
  case congr o l r _ _ _ ih => exact congr o l r ih
  all_goals simp only [Valid] at *
  all_goals try rfl
  all_goals
    simp only [bit, Raw.empty,Raw.lock,Raw.ext,Raw.ann,Raw.id,Raw.terminal,Raw.compose,
      Raw.under,Raw.key,Raw.drop,Raw.forget,Raw.pair,Raw.bind,Raw.liftSub,Raw.liftAnn,
      Raw.includeAt,Raw.includeLocked,Raw.graph,Raw.based,Raw.center,Raw.endPath,Raw.shiftPath,
      Raw.pull,Raw.term,Raw.app,Raw.lam,Raw.modalOpen,Raw.modalLam,Raw.pack,Raw.fst,Raw.snd,
      Raw.fold_call,List.map_cons,List.map_nil,label] at *
    grind only
/-- Even allowing an arbitrary raw expression for the inverse, the
identity law on the based context is impossible whenever the last
map in the comparison is the syntactic shift of a based path. -/
theorem obstruct {th : ModalTheory} (h : ∀ j, th j → Valid j)
    (g a x d u z v f s : Raw) :
    ¬ Derives th (.eq
      (.compose (.based g a x) d (.based g a x) s
        (.compose d u (.based g a x) f (.shiftPath z g v a x)))
      (.id (.based g a x))) := by
  intro e
  have q := invariant h e
  change (bit s && (bit f && false)) = true at q
  simp at q

end
end RSTT.ModalSTT.NoInverse
