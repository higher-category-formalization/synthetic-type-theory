import FlatParameters.PromotionOrdinary

/-! Extract the sections and their start equations from actual local lift data. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def take (d w : Form) := lam (arr I I) fun l =>
  lam (app (horizontal d lo l) lo) fun x => fst (three w lo l x)
def relation (d w : Form) := lam (arr I I) fun l =>
  lam (app (horizontal d lo l) lo) fun x => fst (snd (three w lo l x))

namespace Rows
def D := free 0
def H := free 1
def A := bottom I lo D
def S := take D H
def K := relation D H
def V := all (arr I I) fun l =>
  arr (app (horizontal D lo l) lo) (TT.dsections (horizontal D lo l))
def L := all (arr I I) fun l =>
  all (app (horizontal D lo l) lo) fun x => eq (app (fst (three H lo l x)) lo) x
def P := Diagonal.required I lo hi meet A
def J := TT.innerAt (lam I fun _ => A)
def Y := initialValue I lo A S
def C := constantValue I lo A S
def B := lifts I lo A
def X := app A lo
def Y' := initialValue I lo A (free 2)

theorem ext (Γ : Env) : Extends (Input.stage Γ) [Input.h,Input.d] :=
  Extends.bind (Extends.empty.bind _) _

theorem rowTyped (Γ : Env) : Judges (Input.stage Γ) (A 2) (arr I (U 0) 2) :=
  ofOld (TT.checked 120 rfl) (ext Γ)

theorem sectionsTyped (Γ : Env) : Judges (Input.stage Γ) (S 2) (B 2) := by
  have v : Judges (Input.stage Γ) (S 2) (V 2) := ofOld (TT.checked 120 rfl) (ext Γ)
  have b : Judges (Input.stage Γ) (B 2) (.univ 0) := ofOld (TT.checked 120 rfl) (ext Γ)
  exact v.conv b ((conversion _ _ 50).get (by decide +kernel)).down

theorem innerTyped (Γ : Env) : Judges (Input.stage Γ) (J 2) (.univ 0) :=
  ofOld (TT.checked 145 rfl) (ext Γ)

theorem innerBeta : Conv (J 2) (P 2) :=
  ((conversion _ _ 80).get (by decide +kernel)).down

theorem testTyped (Γ : Env) : Judges (Input.stage Γ) (P 2) (.univ 0) :=
  ofOld (TT.checked 145 rfl) (ext Γ)

theorem startTyped (Γ : Env) : Judges (Input.stage Γ) (K 2) (Y 2) := by
  have r : Judges (Input.stage Γ) (K 2) (L 2) := ofOld (TT.checked 130 rfl) (ext Γ)
  have h : Judges ((Input.stage Γ).bind (B 2)) (Y' 3) (.univ 0) :=
    ofOld (TT.checked 130 rfl) (Extends.bind (ext Γ) _)
  have u : Judges (Input.stage Γ) (Y 2) (.univ 0) := h.inst (sectionsTyped Γ)
  exact r.conv u ((conversion _ _ 75).get (by decide +kernel)).down

theorem objectTyped (Γ : Env) : Judges (Input.stage Γ) (X 2) (.univ 0) :=
  (rowTyped Γ).app (.basic .lo)

theorem constantTyped (Γ : Env) : Judges (Input.stage Γ) (C 2) (.univ 0) := by
  let l := constLine I lo
  let Δ := Input.stage Γ
  have hl : Judges Δ (l 2) (arr I I 2) := .lam (.basic .interval) (.basic .lo)
  have h : Judges Δ (app S l 2)
      (arr (app A (app l lo)) (all I (fun j => app A (app l j))) 2) := (sectionsTyped Γ).app hl
  have hx : Judges (Δ.bind (X 2)) (.var 0) (X 3) := Judges.here
  have hu : Judges Δ (app A (app l lo) 2) (.univ 0) := (rowTyped Γ).app (hl.app (.basic .lo))
  have y := hx.conv (hu.wk (X 2)) (.two (.refl _) (.symm .beta))
  have v := (h.wk (X 2)).app y
  have z := (v.wk (I 0)).app (Judges.here (Γ:=Δ.bind (X 2)) (a:=I 0))
  have k := (objectTyped Γ).wk (X 2)
  have c := z.conv (k.wk (I 0)) (.two (.refl _) .beta)
  exact .pi (objectTyped Γ) (.pi (.basic .interval) (.ident (k.wk (I 0)) c (hx.wk (I 0))))

end Rows
end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
