import SpaceFamilies.Vertical
import GrothSyntax.Endpoints

/-! Read the center supplied by a family of witnesses, then compare
the actual low-face display with the geometric transport display. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.Simplicial.SpaceFamilies
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension DirectedUniverse Split.Parameter

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Transfer.Geometric Families.Covariant

section Application
variable {X Y T : Double.{u}} (A : TypeOver X) (P : TypeOver A.total)

def shift {Z : Double.{u}} (f : Hom Z X) := Split.lift A.d.p A.name f

def app (b : Hom T X) (s : ((TypeOver.pi A P).pull b).Value) :
    (P.pull (shift A b)).Value :=
  applyAt _ ⟨s.map,s.lies.trans (Split.name_pull P.name b).symm⟩

theorem app_pull (b : Hom T X) (s : ((TypeOver.pi A P).pull b).Value) (i : Hom Y T) :
    (app A P (b.comp i) (s.pull i)).map =
      (app A P b s).map.comp (shift (A.pull b) i) := by
  let z := app A P b s
  have h : (lam z).map = s.map :=
    congrArg Sec.map (piEta (b := P.name.comp (shift A b))
      ⟨s.map,s.lies.trans (Split.name_pull P.name b).symm⟩)
  let y : Sec (function A.d.p P.d.p) (encode (P.name.comp (shift A (b.comp i)))).map :=
    ⟨s.map.comp i, (s.pull i).lies.trans (Split.name_pull P.name (b.comp i)).symm⟩
  have e : lam (z.pull (shift (A.pull b) i)) = y := by
    apply Sec.ext
    exact (lam_natural z i).trans (congrArg (fun k => Hom.comp k i) h)
  exact congrArg Sec.map ((congrArg (applyAt (P.name.comp (shift A (b.comp i)))) e.symm).trans
    (piBeta _))

end Application

namespace Center
variable {X T U : Double.{u+1}} (h : IsReedyFibrant (obj X)) (b : Hom T (diagrams X))
  (s : ((witness h).pull b).Value)

abbrev args := (starts h).pull b
abbrev index := shift (starts h) b

def contraction : (paths (lifts h).d).Contraction ((lifts h).name.comp (index h b)) :=
  let z := app (starts h) (contract (lifts h)) b s
  (paths (lifts h).d).external
    ⟨z.map, z.lies.trans (Paths.code_pull (lifts h).d.p (lifts h).name (index h b)).symm⟩

def raw : Hom (args h b).total (Double.power Lower.L (Sec.context generic.{u} tests.inclusion)) :=
  (contraction h b s).center.map

theorem raw_lies :
    (Extension.display Lower.i pointed).comp (raw h b s) = (parameters h).comp (index h b) :=
  (contraction h b s).center.lies.trans
    (congrArg (fun k => Hom.comp k (index h b)) (Lift.recovers (parameters h)))

theorem raw_pull (i : Hom U T) :
    raw h (b.comp i) (s.pull i) = (raw h b s).comp (shift (args h b) i) := by
  have e := app_pull (starts h) (contract (lifts h)) b s i
  apply Hom.ext
  intro m n z
  exact congrArg (fun x => x.val.1.val.2) (Hom.at e z)

def toInput : Hom (args h b).total Action.initialData.{u} :=
  (Start.inputs pointed).hom.comp
    ((Lower.change pointed).hom.comp ((parameters h).comp (index h b)))

def arrow : Hom (args h b).total (Double.power intervalObject
    (Sec.context generic.{u} tests.inclusion)) :=
  (Start.lines _).hom.comp (raw h b s)

theorem input_eq : Action.arrowsToInputs.comp (arrow h b s) = toInput h b := by
  unfold toInput
  rw [← raw_lies h b s]
  rfl

theorem arrow_pull (i : Hom U T) :
    arrow h (b.comp i) (s.pull i) = (arrow h b s).comp (shift (args h b) i) :=
  congrArg (Start.lines _).hom.comp (raw_pull h b s i)

/-- The endpoint is a point of the decoded target. -/
def value : Sec pointed (Action.finish.comp ((Sec.drop pointed Action.start).comp (toInput h b))) :=
  ⟨(atEnd _ 1).comp (arrow h b s),
    congrArg (fun k => Action.finish.comp ((Sec.drop pointed Action.start).comp k))
      (input_eq h b s)⟩

theorem value_pull (i : Hom U T) :
    (value h (b.comp i) (s.pull i)).map = (value h b s).map.comp (shift (args h b) i) :=
  congrArg (atEnd _ 1).comp (arrow_pull h b s i)

theorem vertical :
    ∃ k : Hom (args h b).total Action.P.H,
      Action.P.source.comp k = Action.chosen.comp (toInput h b) ∧
      Action.P.target.comp k = arrow h b s := by
  obtain ⟨k,a,c⟩ := Action.any_lift (arrow h b s)
  exact ⟨k,a.trans (congrArg Action.chosen.comp (input_eq h b s)),c⟩

end Center
/-! The center, the open RS transport term and (A.29).
Paths between the lifts preserve the whole line and the initial point. -/

open Transfer.Geometric Families.Covariant Split.Groth Split.Open

namespace Transport
variable {T : Double.{u+1}} (k : Hom T Action.initialData.{u})
abbrev line := (Sec.drop pointed Action.start).comp k
abbrev point := (Sec.var pointed Action.start).pull k

abbrev interpreted (v : Hom (prod T intervalObject) universeInput.{u}.E) :=
  Eval (@universeInput.model.table) (env universeInput generic_left (line k) (point k)) Groth.out
    (Tagged.Elem.mk (universeInput.atMap (Action.finish.comp (line k))).tag (v.comp (pinAt T 1)))

theorem realization :
    ∃ v : Hom (prod T intervalObject) universeInput.{u}.E,
      Action.arrowsToInputs.comp (curry v) = k ∧ interpreted k v := by
  obtain ⟨v,h,g,e⟩ := Split.Groth.transport universeInput generic_left (line k) (point k)
  refine ⟨v,?_,e⟩
  have r : (postAt intervalObject pointed).comp (curry v) = line k :=
    (congrArg curry h).trans (curry_uncurry _)
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at r z)
    (Hom.at ((at_curry v 0).trans g) z))

/-- Compare any two lifts vertically, relative to both inputs. -/
theorem connect {a b : Hom T (Double.power intervalObject universeInput.{u}.E)}
    (e : Action.arrowsToInputs.comp a = k) (d : Action.arrowsToInputs.comp b = k) :
    ∃ r : Hom T Action.P.H, Action.P.source.comp r = a ∧ Action.P.target.comp r = b := by
  have v := UniverseExtension.Vertical.valid Action.fib.{u}
  have t : Triv Action.P.q := path_trivial v Action.trivial
  let D : Display admissible.{u+1} := ⟨_,_,Action.P.q,v.endpoints⟩
  obtain ⟨l,_,f,_,_⟩ := (Split.criterion v.endpoints (paths_valid D)).mp t
  let y : Hom T (diagonals Action.arrowsToInputs) := Sec.extend a ⟨b,d.trans e.symm⟩
  have g : Action.P.q.comp (l.comp y) = y := congrArg (fun z => Hom.comp z y) f
  exact ⟨l.comp y, congrArg (Sec.drop _ _).comp g, congrArg (Sec.var _ _).map.comp g⟩

end Transport

namespace Center
variable {X T : Double.{u+1}} (h : IsReedyFibrant (obj X)) (b : Hom T (diagrams X))
  (s : ((witness h).pull b).Value)

/-- The witness produces a lift which is vertically homotopic to one
whose last endpoint interprets the actual open action term. -/
theorem typed :
    ∃ v : Hom (prod (args h b).total intervalObject) universeInput.{u}.E,
      Transport.interpreted (toInput h b) v ∧
      ∃ r : Hom (args h b).total Action.P.H,
        Action.P.source.comp r = arrow h b s ∧ Action.P.target.comp r = curry v := by
  obtain ⟨v,e,j⟩ := Transport.realization (toInput h b)
  exact ⟨v,j,Transport.connect _ (input_eq h b s) e⟩

end Center
/-! Recover the actual coded family and its covariance data from an
arbitrary simplicial parameter. -/

open MonoidalCategory Split.VerticalSlice
namespace Probe

abbrev stage (K : SSet.{u+1}) := dataOf (verticalParameter K)

variable {X : Double.{u+1}} {K L : SSet.{u+1}} (h : IsReedyFibrant (obj X)) (s : K ⟶ W h)

def read : Hom (stage K) (witness h).total :=
  extract ((verticalParameterHomEquiv K _).symm s)

def code : Hom (stage K) (diagrams X) := (witness h).projection.comp (read h s)

def proof : ((witness h).pull (code h s)).Value := (fresh (witness h)).pull (read h s)

def pre (i : L ⟶ K) : Hom (stage L) (stage K) :=
  raw (Functor.uncurry.map (ReedySliceRestriction.parameterMap i))

theorem read_pre (i : L ⟶ K) : read h (i ≫ s) = (read h s).comp (pre i) := by
  unfold read
  rw [in_param_inv]
  rfl

theorem code_pre (i : L ⟶ K) : code h (i ≫ s) = (code h s).comp (pre i) :=
  congrArg (witness h).projection.comp (read_pre h s i)

theorem proof_pre (i : L ⟶ K) :
    (proof h (i ≫ s)).map = (proof h s).map.comp (pre i) :=
  congrArg (fresh (witness h)).map.comp (read_pre h s i)

/-- Actual evaluation, including all simplices of K and X. -/
theorem family :
    verticalMappingFamilyEquiv (obj X) (obj Spaces) K (s ≫ forgetWitness h) =
      express ((uncurry (code h s)).comp (Power.turn X (verticalParameter K))) := by
  let p := (map (witness h).projection) ≫ (Power.comparison X Spaces).hom
  let z := (verticalParameterHomEquiv K (obj (witness h).total)).symm s
  have k : (verticalParameterHomEquiv K ((ihom (obj X)).obj (obj Spaces))).symm
      (s ≫ forgetWitness h) = z ≫ p := by
    apply (verticalParameterHomEquiv K _).injective
    rw [Equiv.apply_symm_apply, in_base]
    dsimp only [z]
    rw [Equiv.apply_symm_apply]
    rfl
  change MonoidalClosed.uncurry ((verticalParameterHomEquiv K _).symm _) = _
  rw [k]
  dsimp only [p,Power.comparison]
  rw [← Category.assoc,MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,
    Power.compute]
  rfl

end Probe

end
end RSTT.Simplicial.SpaceFamilies
