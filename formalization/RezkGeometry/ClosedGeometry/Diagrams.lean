import ReedyModel.Parameter.Restriction

/-! Compare the *actual* interpretation of an arbitrary closed family to
the external power. Its display need not itself have terminal base. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Transfer Transfer.Double Families Parameter
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable (A : TypeOver terminal.{u}) {I : Cube sig} (K : Shape I)
abbrev shapeObj := horiz (shape K)
abbrev W := (diagrams A K).total
abbrev proj := (fresh A).map

theorem fibrant : IsReedyFibrant (obj A.total) :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal Restriction.terminalObject _).mp
    (TypeOver.projection_fib A)

def readMap : Hom (prod (W A K) (shapeObj K)) A.total :=
  Sec.extend (Split.forget _) ⟨uncurry (fresh (diagrams A K)).map,
    Restriction.laws (D:=K) A.d.p A.name (.id _)⟩

def encodeMap : Hom (W A K) (Double.power (shapeObj K) A.total) := curry (readMap A K)

def decodeMap : Hom (Double.power (shapeObj K) A.total) (W A K) := by
  let g := Split.forget (Double.power (shapeObj K) A.total)
  let u : Hom (prod (Double.power (shapeObj K) A.total) (shapeObj K)) A.total :=
    uncurry (Hom.id _)
  refine Sec.extend g (p:=(diagrams A K).d.p) (a:=(diagrams A K).name)
    ⟨curry ((proj A).comp u),?_⟩
  refine Eq.trans ?_ (Restriction.code_pull K A.d.p A.name g)
  apply (Extension.classify _).mpr
  rw [uncurry_curry]
  exact ⟨((fresh A).pull u).lies, Hom.ext fun z => False.elim z.2.property.2⟩

variable {V : Double.{u}}

theorem read_natural (g : Hom V (W A K)) :
    (proj A).comp (uncurry ((encodeMap A K).comp g)) =
      uncurry ((fresh (diagrams A K)).map.comp g) := by
  rw [uncurry_pre,uncurry_pre,encodeMap,uncurry_curry]
  rfl

theorem decode_natural (g : Hom V (Double.power (shapeObj K) A.total)) :
    uncurry ((fresh (diagrams A K)).map.comp ((decodeMap A K).comp g)) =
      (proj A).comp (uncurry g) := by
  change uncurry ((curry ((proj A).comp (uncurry (.id _)))).comp g) = _
  rw [uncurry_pre,uncurry_curry]
  rfl

theorem left_inverse :
    (decodeMap A K).comp (encodeMap A K) = .id _ := by
  have e := (decode_natural A K (encodeMap A K)).trans (read_natural A K (.id _))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α:=PUnit.{u+1}) _ _)
    (Hom.at (uncurry_inj e) z))

theorem right_inverse :
    (encodeMap A K).comp (decodeMap A K) = .id _ := by
  apply uncurry_inj
  have e := (read_natural A K (decodeMap A K)).trans (decode_natural A K (.id _))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α:=PUnit.{u+1}) _ _)
    (Hom.at e z))

def identify : Double.Equiv (W A K) (Double.power (shapeObj K) A.total) :=
  ⟨encodeMap A K,decodeMap A K, fun z => Hom.at (left_inverse A K) z,
    fun z => Hom.at (right_inverse A K) z⟩

variable {D F : Shape I} (i : Shape.Inclusion theory D F)

theorem commutes :
    (encodeMap A D).comp (Fibers.total (restrict A i)) =
      (Double.restrict (horizontal (inclusion i)) A.total).comp (encodeMap A F) := by
  apply uncurry_inj
  have a := read_natural A D (Fibers.total (restrict A i))
  have b := congrArg (fun f => Hom.comp f (base (W A F) (horizontal (inclusion i))))
    (read_natural A F (.id _))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α:=PUnit.{u+1}) _ _)
    ((Hom.at a z).trans (Hom.at b z).symm))

def restrictionComparison : Comparison (Fibers.total (restrict A i))
    (Double.restrict (horizontal (inclusion i)) A.total) where
  source := identify A F
  target := identify A D
  comm z := Hom.at (commutes A i) z

theorem criterion :
    Nonempty (test A i).Value ↔ Triv (Double.restrict (horizontal (inclusion i)) A.total) :=
  (Restriction.open_test i A.name A.d.ok).trans ((rectangleTest _).symm.trans
    ((restrictionComparison A i).test.trans (rectangleTest _)))

theorem segal :
    Nonempty (test A horn₂₁InSimplex).Value ↔ IsSegalSpace (obj A.total) := by
  rw [shape_a21, and_iff_right (fibrant A)]
  exact criterion A _

end
end RSTT.Simplicial.Split.ClosedGeometry
