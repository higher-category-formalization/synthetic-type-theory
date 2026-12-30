import DiagonalReading
open RSTT.Simplicial.DiagonalBase Lean

#print axioms geometric
#print axioms realized
#print axioms not_reflected

run_meta do
  for n in [``geometric,``realized,``not_reflected] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do
        throwError "{n} depends on {a}"
