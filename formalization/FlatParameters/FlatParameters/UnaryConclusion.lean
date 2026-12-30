import FlatParameters.UnaryFlat

/-! Specialization to an arbitrary flat unary interval map. The
interval argument of its bounds remains an ordinary variable. -/
namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn Transpose LICS.Mode
set_option maxRecDepth 25000
set_option maxHeartbeats 4400000

variable {Γ : Env} {f u : Expr}

theorem sub_query (s : Sub) (f : Expr) : sub s (query f) = query (sub s f) := by
  rw [query,sub_inst]
  rfl

theorem sub_ordered (s : Sub) (f : Expr) : sub s (ordered f) = ordered (sub s f) := by
  rw [ordered,sub,sub_act,sub_query,constSub _ (Triangle.shapeTyped .empty),
    constSub _ (Triangle.orderingTyped .empty)]
  rfl

theorem sub_faces (s : Sub) (q : Expr) : sub s (pairFaces q) = pairFaces (sub s q) := by
  rw [pairFaces,sub_inst]
  rfl

theorem queryTyped (hf : Judges Γ f (arr I I 0)) :
    Judges Γ (query f) (Triangle.shape.fn B) := by
  have z := Triangle.shapeTyped Γ
  have t : Judges (Γ.bind Triangle.shape) (.var 0) Triangle.shape := .here
  have u : Judges (Γ.bind Triangle.shape) (.one .fst (.var 0)) (I 0) := .fst t
  have v : Judges (Γ.bind Triangle.shape) (.one .fst (.one .snd (.var 0))) (I 0) :=
    .fst (.snd t)
  change Judges Γ f ((I 0).fn (I 0)) at hf
  have h := (hf.wkFn Triangle.shape).applyFn u
  exact .lam z (.pack (BTyped _) h v)

theorem finishAt (hf : Judges Γ f (arr I I 0)) (hu : Judges Γ u (pairFaces (ordered f))) :
    Judges Γ (evaluate finish f u) (pathAt f) := by
  have k := (finishTyped Γ).app hf
  rw [parameters,← sub_replace,sub_fn,sub_faces,sub_ordered,sub_replace
    (required I hi meet (free 0) 1)] at k
  exact k.applyFn hu

theorem flatBounds (r : Units Γ) (e : Tests r Triangle.shape)
    (hf : Judges (Γ.lock flat) f (arr I I 0)) :
    ∃ z, Judges (Γ.lock flat) z (pathAt f) := by
  have q := queryTyped hf
  obtain ⟨z,w,hz,hw⟩ := sortedSquare r e q
  have p := (actTyped 2 (Triangle.shapeTyped _) q).applyFn (Triangle.orderingTyped _)
  exact ⟨_, finishAt hf (pairFacesTyped p hz hw)⟩

abbrev endomaps := arr I I 0
def flatUnary := FlatPi.pi endomaps (required I hi meet (free 0) 1)

theorem freshBounds (Γ : Env) :
    Judges (Γ.snoc flat endomaps) (required I hi meet (free 0) 1) (.univ 0) :=
  ofOld (g:=[endomaps]) (TT.checked 80 rfl) (by
    intro i t h
    cases i with
    | zero => exact ⟨h, Env.use_zero.mpr (LICS.Mode.bottom _)⟩
    | succ i => cases h)

theorem flatUnaryTyped (Γ : Env) : Judges Γ flatUnary (.univ 0) :=
  FlatPi.piTyped ((Judges.basic .interval).fn (.basic .interval)) (freshBounds Γ)

/-- The unit data and the two tests can be supplied in the
context of a fresh flat map. No A4 or separation rule is used. -/
theorem forFlatMaps (r : Units (Γ.snoc flat endomaps)) (e : Tests r Triangle.shape) :
    ∃ z, Judges Γ z flatUnary := by
  have h : Judges ((Γ.snoc flat endomaps).lock flat) (.var 0) endomaps :=
    Judges.top (LICS.Mode.bottom _)
  obtain ⟨z,hz⟩ := flatBounds r e h
  exact ⟨_, FlatPi.lamTyped ((Judges.basic .interval).fn (.basic .interval)) (freshBounds Γ) hz.fromLock⟩

end RSTT.FlatParameters.Probes.Comparison
