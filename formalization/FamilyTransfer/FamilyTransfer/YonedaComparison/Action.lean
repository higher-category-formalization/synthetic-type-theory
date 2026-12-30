import Foundation.RSTT.Simplicial.Yoneda.Yoneda
import FamilyTransfer.LiftsComparison.Transfer

/-! The typed lift-choice and endpoint fragment used in the Yoneda inverse. -/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {decls : List (Arity sig)}
variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {x y c f u g : Tm sig n m}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}


namespace Local

inductive Role where
  | covariance | arrow | source | line | input | contraction | lift | target

/-- A small spine of eliminations. Only the three indicated leaves are
supplied externally. The index is the actual Foundation term. -/
inductive Code (c f u : Tm sig n m) : Role → Tm sig n m → Type where
  | cov : Code c f u .covariance c
  | arg : Code c f u .arrow f
  | val : Code c f u .source u
  | eta {r} : Code c f u .arrow r → Code c f u .line (.extLam line r.openSection)
  | pair {r t} : Code c f u .line r → Code c f u .source t → Code c f u .input (.pair r t)
  | app {r t} : Code c f u .covariance r → Code c f u .input t → Code c f u .contraction (.app r t)
  | fst {r} : Code c f u .contraction r → Code c f u .lift (.fst r)
  | endpoint {r} : Code c f u .lift r → Code c f u .target (.eval r Simplicial.one)

def body (c f u : Tm sig n m) : Code c f u .target (action c f u) :=
  .endpoint (.fst (.app .cov (.pair (.eta .arg) .val)))

theorem raw {r : Tm sig n m} (d : Code c f u .target r) : r = action c f u := by
  cases d with
  | endpoint l =>
    cases l with
    | fst h =>
      cases h with
      | app v w =>
        cases v
        cases w with
        | pair i j =>
          cases j
          cases i with
          | eta e => cases e; rfl

def typed (C : Segal.Covariant B Γ A P) (F : Edge B Γ A x y f)
    (U : HasType B Γ u (fiberAt P x)) {r : Tm sig n m}
    (d : Code C.proof.term f u .target r) :
    HasType B Γ r (fiberAt P y) := by
  rw [raw d]
  exact C.act F U

variable {b t : Hom W D}

/-- A semantic start consists of an arrow and a point over its source. -/
structure Input (p : Hom E D) (b t : Hom W D) where
  edge : Directed b t
  value : Sec p b

/-- The strict interpretation of the contraction of the start extension.
The center is a term over the interpreted shape inclusion. -/
structure Choice (i : Input p b t) where
  center : Lift.Terms i.edge i.value
  unique : ∀ z, center = z

def choose (S : Strict p) (i : Input p b t) : Choice i where
  center := (S.lift i.edge i.value).term
  unique z := (congrArg Lift.term (S.unique (Lift.ofTerm z))).trans (Lift.term_ofTerm z)

def Meaning (p : Hom E D) (b t : Hom W D) : Role → Type (max a e w)
  | .covariance => ULift.{w} (Strict p)
  | .arrow => ULift.{e} (Directed.Arrows b t)
  | .source => ULift.{a} (Sec p b)
  | .line => ULift.{e} (Directed b t)
  | .input => Input p b t
  | .contraction => Σ i : Input p b t, Choice i
  | .lift => Σ i : Input p b t, Lift.Terms i.edge i.value
  | .target => ULift.{a} (Sec p t)

def run (S : Strict p) (d : Directed.Arrows b t) (a : Sec p b) :
    {k : Role} → {z : Tm sig n m} → Code c f u k z → Meaning p b t k
  | _, _, .cov => ⟨S⟩
  | _, _, .arg => ⟨d⟩
  | _, _, .val => ⟨a⟩
  | _, _, .eta e => ⟨Directed.ofTerm (run S d a e).down⟩
  | _, _, .pair i j => ⟨(run S d a i).down, (run S d a j).down⟩
  | _, _, .app i j => ⟨run S d a j, choose (run S d a i).down (run S d a j)⟩
  | _, _, .fst e => ⟨(run S d a e).1, (run S d a e).2.center⟩
  | _, _, .endpoint e => ⟨(Lift.ofTerm (run S d a e).2).endpoint⟩

theorem computes (S : Strict p) (d : Directed.Arrows b t) (a : Sec p b) :
    (run S d a (body c f u)).down = S.transport (Directed.ofTerm d) a :=
  congrArg Lift.endpoint (Lift.ofTerm_term (S.lift (Directed.ofTerm d) a))

theorem ofArrow (S : Strict p) (d : Directed b t) (a : Sec p b) :
    (run S d.term a (body c f u)).down = S.transport d a :=
  (computes S d.term a).trans (congrArg (fun h => S.transport h a) (Directed.ofTerm_term d))

theorem natural {V : Double.{d}} (S : Strict p) (q : Directed b t) (a : Sec p b)
    (i : Hom V W) :
    (run S (q.pre i).term (a.pull i) (body c f u)).down = (run S q.term a (body c f u)).down.pull i := by
  rw [ofArrow, ofArrow, S.pull]

end Local
end RSTT.Simplicial.Transfer.YonedaComparison
