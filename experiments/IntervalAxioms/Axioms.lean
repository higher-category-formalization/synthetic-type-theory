import TriangulatedSyntax
open RSTT.TT RSTT.TT.Form

example : Has [] (basicType .intervalSet 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .apart 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .meetComm 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .joinComm 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .meetAssoc 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .joinAssoc 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .meetAbsorb 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .joinAbsorb 0) (.univ 0) := checked 28 rfl
example : Has [] (basicType .meetDistrib 0) (.univ 0) := checked 28 rfl

example : Has [] (basicType (.emptyElim 0) 0) (.univ 1) := checked 28 rfl
example : Has [] (basicType (.emptyElim 1) 0) (.univ 2) := checked 28 rfl
