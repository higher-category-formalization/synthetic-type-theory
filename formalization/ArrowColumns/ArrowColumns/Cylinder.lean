import ArrowColumns.Presentation

/-!
# Rectangular tests and horizontal cylinders

A path on the rectangular test of bidegree (m,n) is equivalent to a
map from Δ[1] × Δ[m] to the nth horizontal column. Evaluation at
the two ends uses the chosen comparison of the syntactic line with Δ[1].
-/
open CategoryTheory Opposite
open scoped Simplicial MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
open LeanFormalizations.Quasicategories

namespace RSTT.Simplicial.Split.Parameter.ArrowColumns
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {X : Double.{u}} {m n j k : ℕ}

abbrev Column (X : Double.{u}) (n : ℕ) := horizontalColumn (obj X) (op ⦋n⦌)
abbrev Test (m n : ℕ) := boxAt.{u} m n
abbrev Paths (X : Double.{u}) (m n : ℕ) := Pasting.Path (Test.{u} m n) X
abbrev Cylinder (X : Double.{u}) (m n : ℕ) := (Δ[1] : SSet.{u}) ⊗ Δ[m] ⟶ Column X n

def toCylinder (z : Paths X m n) : Cylinder X m n where
  app _ := TypeCat.ofHom fun p => z.app (⟨(Transfer.Reedy.decode p.2, Transfer.Arrow.id n)⟩,
    (Simplex.iso 1).toMap.app (Transfer.Reedy.decode p.1))
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Eq.trans ?_ (z.nat (Transfer.Reedy.read θ.unop) (Transfer.Arrow.id n)
      (⟨(Transfer.Reedy.decode p.2,Transfer.Arrow.id n)⟩,(Simplex.iso 1).toMap.app (Transfer.Reedy.decode p.1)))
    apply congrArg z.app
    exact Prod.ext rfl ((Simplex.iso 1).toMap.nat (Transfer.Reedy.read θ.unop) (Transfer.Reedy.decode p.1))

def ofCylinder (c : Cylinder X m n) : Paths X m n where
  app {l _} p := X.pull (Transfer.Arrow.id l) p.1.down.2
    (c.app (op ⦋l⦌) (Transfer.Reedy.encode ((Simplex.iso 1).inv.app p.2),Transfer.Reedy.encode p.1.down.1))
  nat := by
    intro r s h i θ η p
    obtain ⟨⟨⟨α,β⟩⟩,t⟩ := p
    change X.pull (Transfer.Arrow.id r) (β.comp η) (c.app _ (Transfer.Reedy.encode ((Simplex.iso 1).inv.app
      (Pasting.Line.pull θ η t)),Transfer.Reedy.encode (α.comp θ))) = _
    let w : ((Δ[1] : SSet.{u}) ⊗ Δ[m]) _⦋h⦌ :=
      (Transfer.Reedy.encode ((Simplex.iso 1).inv.app t),Transfer.Reedy.encode α)
    have d := ConcreteCategory.congr_hom (c.naturality (Transfer.Reedy.write θ).op) w
    change c.app _ (Transfer.Reedy.encode (((Simplex.iso 1).inv.app t).comp θ),Transfer.Reedy.encode (α.comp θ)) =
      X.pull θ (Transfer.Arrow.id n) (c.app _ (Transfer.Reedy.encode ((Simplex.iso 1).inv.app t),Transfer.Reedy.encode α)) at d
    have e : (Simplex.iso 1).inv.app (Pasting.Line.pull θ η t) =
        ((Simplex.iso 1).inv.app t).comp θ := (Simplex.iso 1).inv.nat θ t
    rw [e,d,X.comp,X.comp]
    rfl

theorem of_to (z : Paths X m n) : ofCylinder (toCylinder z) = z := by
  apply Hom.ext
  intro r s p
  obtain ⟨⟨⟨α,β⟩⟩,t⟩ := p
  change X.pull (Transfer.Arrow.id r) β
    (z.app (⟨(α,Transfer.Arrow.id n)⟩,(Simplex.iso 1).toMap.app ((Simplex.iso 1).inv.app t))) =
    z.app (⟨(α,β)⟩,t)
  rw [(Simplex.iso 1).right,← z.nat]
  apply congrArg z.app
  exact Prod.ext rfl (Pasting.Line.id t)

theorem to_of (c : Cylinder X m n) : toCylinder (ofCylinder c) = c := by
  apply SSet.hom_ext
  rintro ⟨⟨r⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  change X.pull (Transfer.Arrow.id r) (Transfer.Arrow.id n)
    (c.app _ (Transfer.Reedy.encode ((Simplex.iso 1).inv.app ((Simplex.iso 1).toMap.app (Transfer.Reedy.decode p.1))),
      Transfer.Reedy.encode (Transfer.Reedy.decode p.2))) = c.app _ p
  rw [X.id,(Simplex.iso 1).left,Transfer.Reedy.encode_decode,Transfer.Reedy.encode_decode]
  rfl

def cylinder (X : Double.{u}) (m n : ℕ) : Paths X m n ≃ Cylinder X m n :=
  ⟨toCylinder,ofCylinder,of_to,to_of⟩

end
end RSTT.Simplicial.Split.Parameter.ArrowColumns
