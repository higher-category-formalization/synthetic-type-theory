import ReedyModel.Parameter.Arrows

/-!
# The strict fiber of restriction as an extension type

This calculation is over an arbitrary context and a split family. Both
directions keep the actual diagram. Changing the boundary variable to
its restriction is the only nontrivial inverse law.
-/
namespace RSTT.Simplicial.Split.Parameter.Strict
open Transfer Double Families Transfer.Reedy
noncomputable section
universe u
variable {X : Double.{u}} {I : Cube sig} {D F : Shape I}
  (A : TypeOver X) (i : Shape.Inclusion theory D F)

def family (D F : Shape I) : TypeOver (prod (diagrams A D).total (horiz (shape F))) :=
  A.pull ((diagrams A D).projection.comp (fst _ _))

def prescribed : ((family A D F).pull
    (base (diagrams A D).total (horizontal (inclusion i)))).Value :=
  ⟨uncurry (fresh (diagrams A D)).map,Restriction.laws (D := D) A.d.p A.name (.id _)⟩

def filling : TypeOver (diagrams A D).total :=
  TypeOver.extension i (family A D F) (prescribed A i)

def all : TypeOver X := TypeOver.pi (diagrams A D) (contract (filling A i))

variable {W : Double.{u}}

set_option backward.isDefEq.respectTransparency false
theorem data (u : Hom W (filling A i).total) :
    let g := (filling A i).projection.comp u
    let f := (fresh (filling A i)).map.comp u
    A.d.p.comp (uncurry f) =
      A.name.comp (((diagrams A D).projection.comp g).comp (fst _ _)) ∧
    (Double.restrict (horizontal (inclusion i)) A.d.E).comp f =
      (fresh (diagrams A D)).map.comp g := by
  let k := (filling A i).projection.comp u
  have e := ((fresh (filling A i)).pull u).lies
  have t := (Extension.classify _).mp (e.trans (Extension.name_pull
    (i := horizontal (inclusion i)) (a := (family A D F).name)
    (prescribed A i) k).symm)
  exact ⟨t.1,uncurry_inj t.2⟩

def forgetBoundary : Hom (filling A i).total (diagrams A F).total := by
  let d := (diagrams A D).projection.comp (filling A i).projection
  let f := (fresh (filling A i)).map
  refine Sec.extend d (p := (diagrams A F).d.p) (a := (diagrams A F).name) ⟨f,?_⟩
  refine Eq.trans ?_ (Restriction.code_pull F A.d.p A.name d)
  exact (Extension.classify _).mpr ⟨(data A i (.id _)).1,Hom.ext fun z => False.elim z.2.property.2⟩

def setBoundary : Hom (diagrams A F).total (filling A i).total := by
  let g := Fibers.total (restrict A i)
  refine Sec.extend g (p := (filling A i).d.p) (a := (filling A i).name)
    ⟨(fresh (diagrams A F)).map,?_⟩
  refine Eq.trans ?_ (Extension.name_pull (i := horizontal (inclusion i))
    (a := (family A D F).name) (prescribed A i) g)
  exact (Extension.classify _).mpr ⟨Restriction.laws (D := F) A.d.p A.name (.id _),rfl⟩

theorem square : (Fibers.total (restrict A i)).comp (forgetBoundary A i) =
    (filling A i).projection :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at (data A i (.id _)).2 z))

def comparison : Comparison (filling A i).projection (Fibers.total (restrict A i)) where
  source := ⟨forgetBoundary A i,setBoundary A i,
    fun z => Subtype.ext (Prod.ext (Hom.at (square A i) z) rfl),fun _ => rfl⟩
  target := Telescope.identity _
  comm z := (Hom.at (square A i) z).symm

theorem condition :
    Nonempty (all A i).Value ↔ Nonempty (test A i).Value := by
  rw [all,Telescope.forallAt,Telescope.contractible]
  exact ((rectangleTest _).symm.trans ((comparison A i).test.trans (rectangleTest _))).trans
    (Restriction.open_test i A.name A.d.ok).symm

end
end RSTT.Simplicial.Split.Parameter.Strict
