import UniverseExtension.Univalence

/-! A univalence witness in the split model with the selected based J. -/
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
noncomputable section

/-- All the choices needed for the internal section at one Lean level.
The three inner path displays interpret paths in decoded types, in
their homotopy fibers, and in the universe. The final two interpret
paths in equivalences and in fibers of idToEquiv. -/
structure Univalent where
  Q : Paths family.{u}
  R : Paths (sum family Q.q)
  P : Paths universeDisplay.{u}
  T : Paths (equivalences Q R)
  S : Paths (sum P.q T.q)
  validQ : Valid Q
  validR : Valid R
  validP : Valid P
  validT : Valid T
  validS : Valid S
  j : P.Solution (equivalences Q R)
  e : Sec (witness Q R) identity
  ua : Fibers.equivSection T (term Q R P j e) S

/-- No given path objects, witnesses or universe assumptions are
required. Use the same local-universe choices as the split model. -/
def univalent : Univalent.{u} := by
  let g : Display admissible.{u+1} := ⟨_,_,family,genericReedy⟩
  let Q := paths g
  have v : Valid Q := paths_valid g
  let r : Display admissible.{u+1} := ⟨_,_,sum family Q.q,sum_fib genericReedy v.endpoints⟩
  let R := paths r
  have w : Valid R := paths_valid r
  let p : Display admissible.{u+1} := ⟨_,_,universeDisplay,universe_fib⟩
  let P := paths p
  have h : Valid P := paths_valid p
  let t : Display admissible.{u+1} := ⟨_,_,equivalences Q R,equivalences_fib Q R v w⟩
  let T := paths t
  have k : Valid T := paths_valid t
  let s : Display admissible.{u+1} := ⟨_,_,sum P.q T.q,sum_fib h.endpoints k.endpoints⟩
  let S := paths s
  have l : Valid S := paths_valid s
  let j := basedJ p t
  let e := Classical.choice (id_witness Q R v w)
  exact ⟨Q,R,P,T,S,v,w,h,k,l,j,e,Classical.choice (univalence Q R P j e v w h k l)⟩

end
end RSTT.Simplicial.UniverseExtension.Maps
