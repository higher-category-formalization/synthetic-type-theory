import TriangulatedSyntax
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.TT

#print axioms no_unrestricted
#print axioms rightTriangle
#print axioms leftTriangle
#print axioms transpose_typed
#print axioms spaces_typed
#print axioms cat_typed
#print axioms start_value
#print axioms finish_value
#print axioms projectCat

open Lean in
run_cmd do
  let env ← getEnv
  let mut audited : Nat := 0
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`TriangulatedSyntax).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    audited := audited + 1
  unless audited > 0 do throwError "Missing modules"
  -- Adding a new primitive rule requires reviewing the object theory.
  let manifest := [
    (``Has,[``Has.var,``Has.typeU,``Has.basic,``Has.pi,``Has.sigma,``Has.lam,
      ``Has.app,``Has.ap,``Has.expand,``Has.pack,``Has.fst,``Has.snd,``Has.ident,
      ``Has.refl,``Has.sum,``Has.trunc,``Has.pushout,``Has.left,``Has.right,
      ``Has.flat,``Has.introFlat,``Has.out,``Has.mapFlat,``Has.reprT,``Has.eps,``Has.tiny]),
    (``Basic,[``Basic.interval,``Basic.lo,``Basic.hi,``Basic.meet,``Basic.join,
      ``Basic.botLe,``Basic.leTop,``Basic.leSelf,``Basic.orderUnique,
      ``Basic.unit,``Basic.star,``Basic.empty, ``Basic.intervalSet,``Basic.apart,
      ``Basic.meetComm,``Basic.joinComm,``Basic.meetAssoc,``Basic.joinAssoc,
      ``Basic.meetAbsorb,``Basic.joinAbsorb,``Basic.meetDistrib,``Basic.emptyElim,
      ``Basic.pushElim,``Basic.sumElim,``Basic.truncElim]),
    (``RSTT.TT.Expr,[``RSTT.TT.Expr.var,``RSTT.TT.Expr.univ,``RSTT.TT.Expr.basic,
      ``RSTT.TT.Expr.bind,``RSTT.TT.Expr.one,``RSTT.TT.Expr.two,``RSTT.TT.Expr.pack])]
  for (n,ctors) in manifest do
    let some (.inductInfo i) := env.find? n | throwError "Missing {n}"
    unless i.ctors == ctors do throwError "Review {n} rules"
  logInfo m!"Audited {audited} declarations and {manifest.length} constructor lists."
