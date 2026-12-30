import FlatParameters.TotalFamilies

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def branchType (n : Nat) :=
  arr (onSums n) (piT (decodeType n) fun d => piT (encodeType n) fun e =>
    arr (graph n d e) (conclusion n))
def branch (n : Nat) :=
  lam (onSums n) fun q => lam (decodeType n) fun d => lam (encodeType n) fun e =>
  lam (graph n d e) fun h => args n lam fun x a b f =>
    let s := total x a
    let k := totalAct x a b f
    let r := four d x a b f
    let l := four e x a b f
    let m := rep s k r l
    let u := lam s fun z => split z m (four h x a b f)
    app (app (app (four q x a b f) r) l) u
theorem branchChecked0 : Every .empty (branch 0).read (branchType 0).read :=
  verified (t:=branch 0) (a:=branchType 0) 100 (by unfold derivable; decide +kernel)

theorem branchChecked1 : Every .empty (branch 1).read (branchType 1).read :=
  verified (t:=branch 1) (a:=branchType 1) 100 (by unfold derivable; decide +kernel)


end TotalContraction
end RSTT.FlatParameters.Derivation
