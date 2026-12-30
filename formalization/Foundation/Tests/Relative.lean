import Foundation.RSTT.Identity
import Foundation.RSTT.Simplicial

/-!
# Relative extensionality at the inner horn inclusion

Both section variables are neutral. In the homotopy extension test the
prescribed path is a variable section and need not compute to reflexivity.
-/
namespace Tests.Relative
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Ordinary.Relative

def base : Base theory.bare 0 := ⟨CubeCtx.empty, []⟩
def w : WFContext base .nil := .nil .nil
def T := simplex 2
def H := horn₂₁

def ext {m : Nat} : Ty sig 0 m := .ext H T .unit .unit

def data {m : Nat} {Γ : Ctx sig 0 m} (v : WFContext base Γ) :
    ExtensionData base Γ H T .unit .unit :=
  ⟨horn₂₁InSimplex, v, .unitF (v.rebase (.enter v.wf T)), .unit (v.rebase (.enter v.wf H))⟩

def ctx := (Ctx.nil.snoc ext).snoc ext
def env : WFContext base ctx := (data (data w).form.extend).form.extend
def f : Tm sig 0 2 := .var 1
def g : Tm sig 0 2 := .var 0
def u : HasType base ctx f ext := .var env 1
def v : HasType base ctx g ext := .var env 0

example : TmEq base ctx (.app (happly H T .unit .unit f f) (.refl f))
    (constant T f) (homotopy H T .unit .unit f f) :=
  happlyBeta u

example : Witness base ctx ((premise H T .unit .unit f).arrow
    ((Ty.path ext f g).isEquiv (homotopy H T .unit .unit f g) (happly H T .unit .unit f g))) :=
  equivalenceRule u v

example : Witness base ctx ((premise H T .unit .unit f).arrow
    ((homotopy H T .unit .unit f g).arrow (.path ext f g))) :=
  funextRule u v

def paths : Ty sig 0 0 := .shapePi H (.path .unit .unit .unit)
def W : WFContext base (.snoc .nil paths) :=
  let r := w.rebase (.enter w.wf H)
  (emptyData w (.pathF (.unitF r) (.unit r) (.unit r))).form.extend

def q : Tm sig 1 1 := (Tm.var 0).openSection

example : Witness base (.snoc .nil paths)
    ((Ty.relativeFunext H T (PathEnd.right.space .unit .unit) (.pair .unit q)).arrow
      (.sigmaExt H T .unit (Ty.unit.toPoint .unit) .unit q)) :=
  HomotopyExtension.rule (data W) (.unit (W.rebase (.enter W.wf T))) (Derivation.var W 0).openSection

end Tests.Relative
