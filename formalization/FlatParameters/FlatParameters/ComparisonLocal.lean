import FlatParameters.VertexConclusion

/-! Locality of a type can itself be tested under an assumption
at which that type is local. The two triangles use the ordinary
recovery map, function extensionality and the chosen fiber paths. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 4400000

def rule := all (U 0) fun t => all (U 0) fun w => all (U 0) fun d =>
  arr (TT.localAt t d) (arr (arr t (TT.localAt w d)) (TT.localAt w d))
def term := lam quasi fun inv => lam fe fun ext => lam recoverType fun get =>
  lam (U 0) fun t => lam (U 0) fun w => lam (U 0) fun d =>
  lam (TT.localAt t d) fun h => lam (arr t (TT.localAt w d)) fun g =>
    let c := lam d (const w)
    let y := fun f => lam t fun i => chosen (app g i) f
    let r := lam (arr w d) fun f => chosen h (y f)
    let left := lam d fun x =>
      let s := lam t fun i => six get w d (app g i) (app c x) x (lam w fun _ => refl x)
      six get t d h (y (app c x)) x s
    let right := lam (arr w d) fun f =>
      let z := lam w fun j =>
        let ev := lam (arr w d) fun u => app u j
        let s := lam t fun i => ap ev (snd (fst (app (app g i) f)))
        six get t d h (y f) (app f j) s
      five ext w (const w d) (app c (app r f)) f z
    six inv d (arr w d) c r left right
def args := arr quasi (arr fe (arr recoverType rule))

def compareRule := Unary.params all fun a e m =>
  all (Unary.site a m) fun z => all a fun x => all a fun y =>
    let test := app (Unary.valid a e m) z
    arr (arr (ord m x y) test) (arr (arr (ord m y x) test) test)

def compareTerm := lam rule fun descend => lam (result 0) fun cases =>
  lam Unary.uniqueType fun uniq => Unary.params lam fun a e m =>
  lam (Unary.site a m) fun z => lam a fun x => lam a fun y =>
    let w := Unary.constraints e m z
    let d := fst (snd (snd z))
    let support := snd (snd (snd z))
    let p := ord m x y
    let q := ord m y x
    let test := TT.localAt w d
    let k := two uniq w d
    lam (arr p test) fun l => lam (arr q test) fun r =>
      five descend (either p q) w d (two support x y)
        (two (five cases p q test l r) (const p k) (const q k))

def compareArgs := arr rule (arr (result 0) (arr Unary.uniqueType compareRule))

theorem checked : Every .empty (term 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked : Every .empty (compareTerm 0) (compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def op := Expr.two .app (evaluate (term 0) (qinvRule 0).read extProof.read) recoverOp
def combine := Expr.two .app (evaluate (compareTerm 0) op (Disjunction.choice 0)) Selection.fixedProof.read
def concrete := Unary.specializeAt combine

theorem opTyped (Γ : Env) : Judges Γ op (rule 0) := by
  have a : Judges Γ (term 0) (args 0) := checked.closed 0 Γ
  exact ((a.app (qinv Γ 0)).app (feTyped.closed 0 Γ)).app (recoverTyped.closed 0 Γ)

def concreteRule := all (Unary.site I meet) fun z => all I fun x => all I fun y =>
  let test := app (Unary.valid I hi meet) z
  arr (arr (ord meet x y) test) (arr (arr (ord meet y x) test) test)

theorem concreteTyped (Γ : Env) : Judges Γ concrete (concreteRule 0) := by
  have a : Judges Γ (compareTerm 0) (compareArgs 0) := compareChecked.closed 0 Γ
  have h := ((a.app (opTyped Γ)).app (Disjunction.choiceTyped Γ 0)).app
    (Selection.fixedTyped.closed 0 Γ)
  exact ((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)

end RSTT.FlatParameters.Probes.Descent
