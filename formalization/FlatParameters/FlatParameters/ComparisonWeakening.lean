import FlatParameters.ComparisonDisplay

/-! The input units and the simplex tests can be taken once in
the starting context. All restrictions to comparison branches and
fresh flat cubes are actual modal weakenings. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Transpose Comparison LICS.Mode
set_option maxRecDepth 24000
set_option maxHeartbeats 3300000
variable {Γ Δ : Env} {r : Ren} {a x q : Expr}

theorem asSub (r : Ren) (t : Expr) : rename r t = sub (Expr.var ∘ r) t := by
  rw [← ren_sub,sub_id]

theorem fixedShape (r : Ren) (hx : Judges .empty x a) : rename r x = x := by
  rw [asSub,constSub _ hx]

theorem renSimple (r : Ren) (a : Expr) :
    rename r (simpAt a) = simpAt (rename r a) := by
  rw [simpAt,ren_inst]
  rfl

theorem renRestrict (r : Ren) (a b m d : Expr) :
    rename r (Comparison.restrict a b m d) =
      Comparison.restrict (rename r a) (rename r b) (rename r m) (rename r d) := by
  simp only [asSub,Comparison.restrict,sub_invertible,sub_fn,sub_pre]

theorem renTest (r : Ren) (x a b f : Expr) :
    rename r (comparison x a b f) =
      comparison (rename r x) (rename r a) (rename r b) (rename r f) := by
  simp only [asSub,comparison,Detection.flatTest,sub_invertible,sub_fn,sub_post,sub]

def changeUnits (u : Units Γ) (e : RenOK (Γ.lock flat) (Δ.lock flat) r) : Units Δ where
  SV := rename r u.SV
  SB := rename r u.SB
  ηV := rename r u.ηV
  ηB := rename r u.ηB
  typedV := u.typedV.ren e
  typedB := u.typedB.ren e
  unitV := by
    have k := u.unitV.ren e
    rw [ren_fn,fixedShape _ (VTyped .empty)] at k
    exact k
  unitB := by
    have k := u.unitB.ren e
    rw [ren_fn,fixedShape _ (BTyped .empty)] at k
    exact k
  localV := by
    obtain ⟨_,k⟩ := u.localV
    exact ⟨_,by rw [← renSimple]; exact k.ren e⟩
  localB := by
    obtain ⟨_,k⟩ := u.localB
    exact ⟨_,by rw [← renSimple]; exact k.ren e⟩
  universal := by
    obtain ⟨_,k⟩ := u.universal
    have t := k.ren e
    rw [renRestrict,fixedShape _ (VTyped .empty)] at t
    exact ⟨_,t⟩

theorem changeTests {u : Units Γ} (e : RenOK (Γ.lock flat) (Δ.lock flat) r)
    (hx : Judges .empty x (.univ 0)) (h : Tests u x) : Tests (changeUnits u e) x := by
  obtain ⟨⟨_,s⟩,⟨_,t⟩⟩ := h
  have a := s.ren e
  have b := t.ren e
  rw [renTest,fixedShape _ hx,fixedShape _ (VTyped .empty)] at a
  rw [renTest,fixedShape _ hx,fixedShape _ (BTyped .empty)] at b
  exact ⟨⟨_,a⟩,⟨_,b⟩⟩

theorem changeCube {n : Nat} (h : Judges Γ q (cubes n Derivation.GluingHorn.Unary.base))
    (e : RenOK Γ Δ r) : Judges Δ (rename r q) (cubes n Derivation.GluingHorn.Unary.base) := by
  have k := h.ren e
  rw [fixedShape _ (cubesTyped n (Derivation.GluingHorn.Unary.baseTyped .empty))] at k
  exact k

theorem valueRen (r : Ren) (p : List Expr) (q : Expr) :
    rename r (Points.value p q) = Points.value (p.map (rename r)) (rename r q) := by
  induction p generalizing q with
  | nil => rfl
  | cons i p ih => rw [Points.value,ih,rename,List.map_cons,Points.value]

end RSTT.FlatParameters.Probes.Descent
