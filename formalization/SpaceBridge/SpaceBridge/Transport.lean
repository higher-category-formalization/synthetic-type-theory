import SpaceBridge.Equivalence
import HigherToposTheory.Chapter4.PointedYonedaTransport

/-! Lifting arbitrary simplicial parameters to apply the directed action. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open MonoidalCategory Transfer.Double Transfer.Geometric Families.Covariant Families.Universe
open Families Split.External.Native
namespace Transport

abbrev elements := rowZero.obj (obj (Sec.context generic.{u} tests.inclusion))
variable {K : SSet.{u+1}} {X : Double.{u+1}}

/-- Regard a row parameter as a vertically discrete parameter. -/
def context (K : SSet.{u+1}) : Double.{u+1} where
  level m _ := K _⦋m⦌
  pull i _ x := K.map (write i).op x
  id _ := ConcreteCategory.congr_hom (K.map_id _) _
  comp _ _ _ _ _ := ConcreteCategory.congr_hom (K.map_comp _ _).symm _

theorem write_read {m n : SimplexCategoryᵒᵖ} (i : m ⟶ n) :
    (write (Reedy.read i.unop)).op = i := by
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext'
  ext
  rfl

def row (a : Hom (context K) X) : K ⟶ rowZero.obj (obj X) where
  app m := TypeCat.ofHom (@a.app m.unop.len 0)
  naturality _ _ i := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (@a.app _ 0) (congrArg (fun j => K.map j x) (write_read i).symm)).trans
      (a.nat (Reedy.read i.unop) (.id 0) x)

def prism (a : Hom (Double.prod (context K) intervalObject) X) :
    K ⊗ Δ[1] ⟶ rowZero.obj (obj X) where
  app m := TypeCat.ofHom fun z => @a.app m.unop.len 0 (z.1,Reedy.decode z.2)
  naturality := by
    intro m n i
    apply ConcreteCategory.hom_ext
    intro z
    refine Eq.trans ?_ (a.nat (Reedy.read i.unop) (.id 0) (z.1, Reedy.decode z.2))
    exact congrArg (fun y => @a.app _ 0 (y, Reedy.decode ((Δ[1] : SSet.{u+1}).map i z.2)))
      (congrArg (fun j => K.map j z.1) (write_read i).symm)

theorem liftRow (a : K ⟶ rowZero.obj (obj X)) : ∃ x, row x = a := by
  let D := verticallyDiscreteAdjRowZero.{u+1}
  let f := (D.homEquiv _ _).symm a
  have e : D.unit.app K ≫ rowZero.map f = a :=
    (D.homEquiv_unit _ _ f).symm.trans (Equiv.apply_symm_apply _ _)
  let x : Hom (context K) X := {
    app := fun {m n} z => (f.app (op ⦋m⦌)).app (op ⦋n⦌) z
    nat := by
      intro i j m n b c z
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (f.naturality (write b).op) (op ⦋j⦌)) z).trans
          (congrArg (((obj X).map (write b).op).app (op ⦋j⦌))
            (ConcreteCategory.congr_hom ((f.app (op ⦋m⦌)).naturality (write c).op) z)) |>.trans (X.comp (.id m) c b (.id j) _) }
  exact ⟨x,e⟩

theorem liftPrism (a : K ⊗ Δ[1] ⟶ rowZero.obj (obj X)) :
    ∃ s : Hom (context K) (Double.power intervalObject X), prism (Double.uncurry s) = a := by
  obtain ⟨x,rfl⟩ := liftRow a
  let j : Hom (Double.prod (context K) intervalObject) (context (K ⊗ Δ[1])) :=
    ⟨fun z => (z.1, Reedy.encode z.2), fun _ _ _ => rfl⟩
  refine ⟨Double.curry (x.comp j),?_⟩
  rw [Double.uncurry_curry]
  ext m z
  exact congrArg (fun y => @x.app m.unop.len 0 (z.1,y)) (Reedy.encode_decode z.2)

theorem faithful {s t : Hom (context K) X} (e : row s = row t) : s = t := by
  apply Hom.ext
  intro m n z
  let j : Transfer.Arrow n 0 := ⟨fun _ => 0,fun _ => le_rfl⟩
  have h : (context K).pull (.id m) j z = z := ConcreteCategory.congr_hom (K.map_id _) _
  rw [← h,s.nat,t.nat]
  have eq : @s.app m 0 z = @t.app m 0 z := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋m⦌)) z
  rw [eq]

variable {a : K ⊗ Δ[1] ⟶ codes.{u}} {x : K ⟶ elements.{u}}

/-- The transport family is defined by the existing comparison, with
its actual input point. It has not been chosen using HCFP evaluation. -/
structure Probe (a : K ⊗ Δ[1] ⟶ codes.{u}) (x : K ⟶ elements.{u}) where
  arr : Hom (context K) Action.arrows
  pt : Hom (context K) (Inverse.total (Action.start.comp arr))
  base : prism (Double.uncurry arr) = a
  lies : (Inverse.proj _).comp pt = .id _
  input : row ((Inverse.decode _).tag.comp pt) = x

theorem probe (h : x ≫ family = SSet.ι₀ ≫ a) : Nonempty (Probe a x) := by
  obtain ⟨s,rfl⟩ := liftPrism a
  obtain ⟨y,rfl⟩ := liftRow x
  have e : pointed.comp y = Action.start.comp s := faithful h
  let z : Hom (context K) (Inverse.total (Action.start.comp s)) :=
    Sec.extend (.id _) ⟨Inverse.raw.comp y,Hom.ext fun t => (y.app t).property.trans (congrArg tests.inclusion.app (Hom.at e t))⟩
  refine ⟨⟨s,z,rfl,rfl,?_⟩⟩
  exact congrArg row (Hom.ext fun t => Subtype.ext (Prod.ext (Hom.at e t).symm rfl))

namespace Probe
variable (p : Probe a x)

def act : K ⟶ elements.{u} :=
  row ((Inverse.decode (Action.finish.comp p.arr)).tag.comp
    ((Inverse.read (Action.comparison.comp p.arr)).comp p.pt))

def path : K ⊗ Δ[1] ⟶ elements.{u} :=
  prism (Double.uncurry (Action.chosen.comp ((Inverse.input p.arr).comp p.pt)))

theorem over : p.path ≫ family = a := by
  refine Eq.trans ?_ p.base
  exact congrArg prism (congrArg Double.uncurry ((congrArg (fun f => Hom.comp f ((Inverse.input p.arr).comp p.pt)) Action.over).trans
    (congrArg p.arr.comp p.lies)))

theorem source : SSet.ι₀ ≫ p.path = x := by
  refine Eq.trans ?_ p.input
  exact congrArg row (congrArg (fun f => Hom.comp f ((Inverse.input p.arr).comp p.pt)) Action.starts)

theorem target : SSet.ι₁ ≫ p.path = p.act := by
  change row ((atEnd _ 1).comp (Action.chosen.comp ((Inverse.input p.arr).comp p.pt))) = _
  unfold act
  apply congrArg row
  apply Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext (Hom.at (congrArg Action.finish.comp Action.over) ((Inverse.input p.arr).app (p.pt.app z)))
    (Hom.at (Inverse.computes p.arr) (p.pt.app z)).symm)

end Probe
end Transport

end
end RSTT.Simplicial.SpaceBridge
