import FlatParameters.ComparisonBranch

/-! Descend the comparison display by insertion sort, with a
separate local context for each comparison branch. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Derivation.GluingHorn Threshold Points
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000
variable {Γ Δ : Env} {x y z : Expr} {r : Ren} {p q : List Expr}

def OnFlags (Γ : Env) (z : Expr) (p : List Expr) :=
  ∀ (Δ : Env) (r : Ren), RenOK Γ Δ r → ∀ {q : List Expr},
    (p.map (rename r)).Perm q → Chain Δ q → succeeds Δ (rename r z)

theorem OnFlags.ren (h : OnFlags Γ z p) (e : RenOK Γ Δ r) :
    OnFlags Δ (rename r z) (p.map (rename r)) := by
  intro Θ s d q m c
  rw [ren_ren]
  apply h _ _ (compRen e d) _ c
  rw [List.map_map] at m
  have a : rename s ∘ rename r = rename (s ∘ r) := funext (ren_ren r s)
  rw [a] at m
  exact m

theorem OnFlags.perm (h : OnFlags Γ z p) (m : p.Perm q) :
    OnFlags Γ z q := by
  intro Δ r e v t c
  exact h _ _ e ((m.map (rename r)).trans t) c

theorem OnFlags.finish (h : OnFlags Γ z p) (c : Chain Γ p) : succeeds Γ z := by
  have m : (p.map (rename id)).Perm p := by
    rw [show rename id = id from funext rename_id,List.map_id]
  simpa only [rename_id] using h _ _ (reflRen _) m c

theorem OnFlags.tail (h : OnFlags Γ z (x::p)) (b : ∀ i ∈ p, Above Γ x i) :
    OnFlags Γ z p := by
  intro Δ r e q m c
  apply h _ _ e (m.cons (rename r x))
  apply List.pairwise_cons.mpr
  refine ⟨?_, c⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (m.mem_iff.mpr hi)
  exact (b j hj).ren e

theorem chainHead (hx : Judges Γ x eye) (hp : Point Γ (y::p))
    (b : Above Γ x y) (c : Chain Γ (y::p)) : Chain Γ (x::y::p) := by
  refine List.pairwise_cons.mpr ⟨?_,c⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact b
  · exact Above.trans hx hp.head (hp i hi) b ((List.pairwise_cons.mp c).1 _ h)

theorem insert (hz : Judges Γ z Unary.base) (hx : Judges Γ x eye) (hp : Point Γ p)
    (c : Chain Γ p) (h : OnFlags Γ z (x::p)) : succeeds Γ z := by
  generalize hn : p.length = n
  induction n generalizing Γ x z p with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero hn
    subst p
    exact h.finish (by simp only [Chain,List.pairwise_singleton])
  | succ n ih =>
    cases p with
    | nil => cases hn
    | cons y p =>
    have hn' : (p.map (rename Nat.succ)).length = n := by rw [List.length_map]; exact Nat.succ.inj hn
    have hy := hp.head
    apply branch hz hy hx
    · let Δ := Γ.bind (below y x)
      have e : RenOK Γ Δ Nat.succ := RenOK.weak
      have a := h.ren e
      rw [List.map_cons,List.map_cons] at a
      have b := a.finish (chainHead (hx.ren e) (pointRen hp e)
        (Above.fresh Γ x y) (chainRen c e))
      rw [rename_succ] at b
      exact b
    · let Δ := Γ.bind (below x y)
      have e : RenOK Γ Δ Nat.succ := RenOK.weak
      have a := (h.perm (List.Perm.swap y x p)).ren e
      rw [List.map_cons,List.map_cons] at a
      have b : ∀ i ∈ rename Nat.succ x :: p.map (rename Nat.succ), Above Δ (rename Nat.succ y) i := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · exact Above.fresh Γ y x
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
          exact ((List.pairwise_cons.mp c).1 j hj).ren e
      have k := ih (renBase hz e) (hx.ren e) (pointRen hp.tail e)
        (chainRen (List.pairwise_cons.mp c).2 e) (a.tail b) hn'
      rw [rename_succ] at k
      exact k

theorem sorted (hz : Judges Γ z Unary.base) (hp : Point Γ p) (h : OnFlags Γ z p) :
    succeeds Γ z := by
  induction p generalizing Γ z with
  | nil => exact h.finish (List.Pairwise.nil)
  | cons x p ih =>
    apply ih hz hp.tail
    intro Δ r e q m c
    have a := h.ren e
    rw [List.map_cons] at a
    exact insert (renBase hz e) (hp.head.ren e) (pointPerm (pointRen hp.tail e) m)
      c (a.perm (m.cons _))

end RSTT.FlatParameters.Probes.Descent
