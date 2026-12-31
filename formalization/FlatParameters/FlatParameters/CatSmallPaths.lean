import FlatParameters.CatSmallRelation
import FlatParameters.FamilyNames

/-! For an embedding into the small universe, equivalences of the
decoded types form a small reflexive relation. Ordinary univalence
gives an equality of decoded types, and the projection of a path in
the decoder fiber gives the comparison required by SmallRelation. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000

namespace SmallRelation

def mapType := all (U 0) fun a => all (U 0) fun b =>
  arr (eq a b) (Canonical.equiv a b)

def embeds (t f : Form) := all (U 0) fun a =>
  let s := Form.fiber t f a
  all s fun u => all s fun v => eq u v

def reflect (t f h x : Form) := lam t fun y =>
  let a := app f x
  let b := app f y
  let s := Form.fiber t f b
  lam (Canonical.equiv a b) fun e =>
    let p := fst (fst (app (binary .ua a b) e))
    ap (lam s fst) (three h b (pair s x p) (pair s y (refl b)))

def embedded := all (U 1) fun t => all (arr t (U 0)) fun f =>
  arr (embeds t f) (Grid.smallPaths t)
def inputs := arr rule (arr mapType embedded)

def byEmbedding := lam rule fun k => lam mapType fun i =>
  lam (U 1) fun t => lam (arr t (U 0)) fun f => lam (embeds t f) fun h =>
    lam t fun x =>
      let a := app f x
      let d := lam t fun y => Canonical.equiv a (app f y)
      five k t x d (three i a a (refl a)) (reflect t f h x)

theorem embeddingChecked : Every .empty (byEmbedding 0) (inputs 0) :=
  validate (by unfold accepts; decide +kernel)

def embeddedOp := evaluate (byEmbedding 0) (proof 0) (Canonical.canonicalMap 0 0)
theorem embeddedTyped (Γ : Env) : Judges Γ embeddedOp (embedded 0) := by
  have k : Judges Γ (byEmbedding 0) (inputs 0) := embeddingChecked.closed 0 Γ
  exact (k.app (checked.closed 0 Γ)).app (Canonical.mapTyped Γ 0)

end SmallRelation

def catSmallOp := Expr.two .app (evaluate SmallRelation.embeddedOp TT.cat TT.objects)
  FamilyPaths.objectProof

theorem catSmallPaths (Γ : Env) :
    Judges Γ catSmallOp (Grid.smallPaths (fun _ => TT.cat) 0) := by
  have k := ((SmallRelation.embeddedTyped Γ).app (Categories.categoryTyped Γ)).app
    (Categories.objectsTyped Γ)
  exact k.app (FamilyPaths.objectEmbedding Γ)

end RSTT.FlatParameters.Derivation.HomLocality
