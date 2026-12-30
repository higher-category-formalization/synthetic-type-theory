import FlatParameters.Script

/-! A deformation of the identity is invertible, without funext.
The two directions on the endpoint paths are related by induction. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def homId (a f : Script) := piT a fun x => path (app f x) x
def deformType (i : Nat) := piT (U i) fun a =>
  piT (arr a a) fun f => arr (homId a f) (eqv a a f)

def joinPath (i : Nat) (a x y z p q : Script) :=
  elim i a y (lam a fun w => lam (path y w) fun _ => path x w) p z q

def liftForward (i : Nat) (a y u v k r : Script) :=
  elim i a u (lam a fun t => lam (path u t) fun _ => path t y) r v k

def pullPath (i : Nat) (a y u v k r : Script) :=
  app (asT (elim i a u (lam a fun t => lam (path u t) fun _ =>
    arr (path t y) (path u y)) (idF (path u y)) v k)
    (arr (path v y) (path u y))) r

def cancelPath (i : Nat) (a y u v k r : Script) :=
  elim i a u (lam a fun t => lam (path u t) fun l =>
    path (pullPath i a y u t l (liftForward i a y u t l r)) r) (refl r) v k

def deform (i : Nat) := lam (U i) fun a =>
  lam (arr a a) fun f => lam (homId a f) fun h =>
  let b := fiberT a f
  let back := fun x y q => pair (b y) x (pullPath i a y (app f x) x (app h x) q)
  let center := fun y => back y y (refl y)
  lam a fun y => pair (contr (b y)) (center y) (lam (b y) fun z =>
    split z (lam (b y) fun w => path (center y) w) (lam a fun x =>
    lam (path (app f x) y) fun r =>
      let q := liftForward i a y (app f x) x (app h x) r
      let walk := elim i a x (lam a fun t => lam (path x t) fun p =>
        path (center t) (back x t p)) (refl (center x)) y q
      let step₁ := asT walk (path (center y) (back x y q))
      let step₂ := ap (lam (path (app f x) y) (pair (b y) x))
        (asT (cancelPath i a y (app f x) x (app h x) r)
          (path (pullPath i a y (app f x) x (app h x) q) r))
      joinPath i (b y) (center y) (back x y q) (pair (b y) x r) step₁ step₂))

theorem deformTyped :
    Every .empty (deform 0).read (deformType 0).read :=
  verified (t := deform 0) (a := deformType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
