import FlatParameters.GlueLiftApplication

/-! The identity of the decoding family preserves coherent local
edges. Its image on a section computes to the η-expansion. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows)
open Promotion.DiagramTest (P pTyped)
set_option maxRecDepth 28000
set_option maxHeartbeats 4400000

def idFamily (x f : Form) := lam x fun z => lam (app f z) id
def idRule := all (U 0) fun i => all (mapType i) fun m => all (U 1) fun x =>
  all (arr x (U 0)) fun f => markMap i m x f f (idFamily x f)
def idTerm := lam (U 0) fun i => lam (mapType i) fun m => lam (U 1) fun x =>
  lam (arr x (U 0)) fun f => lam (arr i x) fun u =>
    let a := GluingHorn.mapTo i f u
    let s := rows i a
    lam s fun v => lam (two m a v) fun e =>
      let w := lam i (app v)
      carry 0 s (app m a) v e w (back 0 s w v (unary .eta v))

theorem idChecked : Every .empty (idTerm 0) (idRule 0) :=
  validate (by unfold accepts; decide +kernel)

def idProof := evaluate (evaluate (idTerm 0) (I 0) (P 0)) TT.cat TT.objects
def identity := Expr.bind .lam TT.cat (Canonical.idFn (Display.eval TT.objects))

theorem identityTyped (Γ : Env) : Judges Γ identity (RelativeGluing.Map TT.cat TT.objects TT.objects) :=
  .lam (Categories.categoryTyped Γ) (Canonical.idTyped (Display.evalTyped (Categories.objectsTyped Γ)))

theorem keepsIdentity (Γ : Env) :
    Judges Γ idProof (Preserves TT.cat TT.objects TT.objects identity) := by
  have t := ((RelativeGluing.specialize idChecked Γ).app (.basic .interval)).app (pTyped Γ)
  exact (t.app (Categories.categoryTyped Γ)).app (Categories.objectsTyped Γ)

theorem decoderSelection {Γ : Env} (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c) :
    ∃ z, Judges Γ z (Selected TT.cat TT.objects TT.objects identity) := by
  obtain ⟨_,hm⟩ := Probes.Descent.locality sep c b
  exact openSelection hm (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (identityTyped Γ) (Categories.decoder Γ) (Categories.decoder Γ)
    (keepsIdentity Γ)

end RSTT.FlatParameters.Derivation.GlueLift
