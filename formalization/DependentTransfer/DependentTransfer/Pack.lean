import DependentTransfer.Curried

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

namespace Curried

variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))
variable (k : Hom (U I a).total J.X)

abbrev Z := J.atMap (k.comp (Pairs.close (T I) (out I a)))
abbrev space := (T I).pi ((out I a).pi (Z I J a k))
abbrev two := ((env₃ I J a h k).extend (T I)).extend (out I a)

theorem pack : Reindexes (@Model.table _ (model I J))
    ((env₃ I J a h k).extend (U I a)) (two I J a h k)
    Point.var TSub.pack (Pairs.close (T I) (out I a)) := by
  refine ⟨⟨.id WF.nil,rfl⟩,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    let g := (T I).projection.comp (out I a).projection
    exact Eval.pair (T := (T I).pull g) (Z := (out I a).pull (Probe.up (T I) g))
      (s := (fresh (T I).forget).pull (out I a).projection)
      (r := fresh (out I a).forget) (.var _ 1) (.var _ 0)
  | succ i => exact Eval.var _ i.succ.succ


theorem products {L : Open.Profile} {t : Table.{u} L} {n m : Nat} {B : Stage n}
    {W : Double.{u}} {e : Env B m W} {A : Ty sig n m} {P : Ty sig n (m+1)}
    {T : FamilyAt W} {Z : FamilyAt T.total} (u : Named (@t) e (.sigma A P) (T.sigma Z)) :
    Named (@t) e A T ∧ Named (@t) (e.extend T) P Z := by
  generalize eq : T.sigma Z = Q at u
  cases u with
  | sigma l r =>
    obtain ⟨h,q⟩ := Tagged.Ty.sigma_inj eq
    cases h
    cases q
    exact ⟨l,r⟩

theorem name : Named (@Model.table _ (model I J)) (env₃ I J a h k) src (space I J a k) := by
  have p := (familyName I J a h k).action (pack I J a h k)
  rw [Ty.ps_id] at p
  have q := products (T := T I) (Z := out I a) (cosliceName I J a h k)
  exact .pi q.1 (.pi q.2 p)

end Curried

end
end RSTT.Simplicial.Split.External.DepTransfer
