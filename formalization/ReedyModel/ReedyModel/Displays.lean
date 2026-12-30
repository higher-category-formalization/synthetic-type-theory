import ReedyModel.LocalUniverses
import Foundation.Semantics.Descent.Inversion

/-!
# Display of an ordinary RSTT type in the split Reedy model

The display is independent of both environments. Only its name can
depend on the interpreted terms and points. An ill-formed inclusion
gets a default so that this operation is total on raw types.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families Transfer.Reedy
universe u
noncomputable section
open Classical

namespace Layout

abbrev Obj := Display admissible.{u}
def one : Obj.{u} := (TypeOver.unit terminal.{u}).d

def product (A C : Obj.{u}) : Obj.{u} :=
  ⟨_,_,function A.p C.p,function_fib A.ok C.ok⟩

def dependentPair (A C : Obj.{u}) : Obj.{u} :=
  ⟨_,_,sum A.p C.p,sum_fib A.ok C.ok⟩

def identity (A : Obj.{u}) : Obj.{u} :=
  ⟨_,_,(paths A).q,(paths_valid A).endpoints⟩

def extension {I : Cube sig} (φ ψ : Shape I) (A : Obj.{u}) : Obj.{u} :=
  if h : Nonempty (Shape.Inclusion theory φ ψ) then
    ⟨_,_,Extension.display (horizontal (inclusion h.some)) A.p,shape_fibration h.some _ A.ok⟩
  else one

def ofTy {n m} : Ty sig n m → Obj.{u}
  -- Raw fallback only. A bare language cannot form a symbol.
  | .unit | .symbol .. => one
  | .path A _ _ => identity (ofTy A)
  | .pi A P => product (ofTy A) (ofTy P)
  | .sigma A P => dependentPair (ofTy A) (ofTy P)
  | .ext φ ψ P _ => extension φ ψ (ofTy P)

@[simp] theorem points {n m k} (A : Ty sig n m) (ρ : PSub sig n k) :
    ofTy.{u} (A.ps ρ) = ofTy A :=
  match A with
  | .unit | .symbol .. | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, ofTy, points]

@[simp] theorem terms {n m k} (A : Ty sig n m) (σ : TSub sig n m k) :
    ofTy.{u} (A.sub σ) = ofTy A :=
  match A with
  | .unit | .symbol .. | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, ofTy, terms]

theorem conversion {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {A C : Ty sig n m}
    (e : TyEq B Γ A C) : ofTy.{u} A = ofTy C :=
  match e with
  | .tyRefl _ | .symbolEq .. => rfl
  | .tySym e => (conversion e).symm
  | .tyTrans e f => (conversion e).trans (conversion f)
  | .pathEq e _ _ => congrArg identity (conversion e)
  | .piEq _ e f | .sigmaEq _ e f => by simp only [ofTy, conversion e, conversion f]
  | .extEq _ _ e _ => congrArg (extension _ _) (conversion e)

variable {X : Double.{u}} {I : Cube sig} {φ ψ : Shape I}

theorem extension_eq (i : Shape.Inclusion theory φ ψ)
    (Z : TypeOver (prod X (horiz (shape ψ))))
    (b : (Z.pull (base X (horizontal (inclusion i)))).Value) :
    extension φ ψ Z.d = (TypeOver.extension i Z b).d := by
  rw [extension,dite_eq_left (show Nonempty (Shape.Inclusion theory φ ψ) from ⟨i⟩)]
  rfl

theorem pi_eq (A : TypeOver X) (C : TypeOver A.total) :
    product A.d C.d = (A.pi C).d := rfl

theorem sigma_eq (A : TypeOver X) (C : TypeOver A.total) :
    dependentPair A.d C.d = (A.sigma C).d := rfl

theorem path_eq (A : TypeOver X) (x y : A.Value) :
    identity A.d = (A.identity x y).d := rfl

end Layout
end
end RSTT.Simplicial.Split.Geometry
