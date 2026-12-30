import FlatParameters.GlobalExt
import FlatParameters.TotalReflectionFlat

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def constant (t a : Script) := lam a fun x => lam t fun _ => x
def nullType (n : Nat) := piT (U 0) fun t => piT (U n) fun a =>
  arr (contr a) (eqv a (arr t a) (constant t a))
def nullArgs (n : Nat) := arr (extTypeAt 0 n) (arr (qinvType n) (nullType n))
def nullProof (n : Nat) := lam (extTypeAt 0 n) fun fe => lam (qinvType n) fun q =>
  lam (U 0) fun t => lam (U n) fun a => lam (contr a) fun c =>
    let b := arr t a
    let f := constant t a
    let g := lam b fun _ => fst c
    let l := lam a (app (snd c))
    let r := lam b fun w =>
      app (app (app (app (app fe t) (lam t fun _ => a)) (lam t fun _ => fst c)) w)
        (lam t fun v => app (snd c) (app w v))
    app (app (app (app (app (app q a) b) f) g) l) r
theorem nullProofChecked0 : Every .empty (nullProof 0).read (nullArgs 0).read :=
  verified (t:=nullProof 0) (a:=nullArgs 0) 100 (by unfold derivable; decide +kernel)

theorem nullProofChecked1 : Every .empty (nullProof 1).read (nullArgs 1).read :=
  verified (t:=nullProof 1) (a:=nullArgs 1) 100 (by unfold derivable; decide +kernel)



end TotalContraction
end RSTT.FlatParameters.Derivation
