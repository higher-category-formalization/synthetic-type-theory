import GrothSyntax.Total

/-! Ordinary functions between varying decoded types, with the base
parameter preserved. The example uses four open variables. -/
namespace RSTT.Simplicial.Split.Groth
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal External
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

namespace SumIso

variable (I : Input.{u})

abbrev X := (I.baseTy terminal).forget
abbrev El := (fiberOn I terminal).forget

def object : Double.Equiv (X I).total I.X where
  hom := (I.baseTy terminal).newest.point
  inv := Sec.extend (a := (Split.forget terminal)) (p := Split.forget I.X) (Split.forget I.X) ⟨.id _,rfl⟩
  left _ := Subtype.ext (Prod.ext ((show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _) rfl)
  right _ := rfl

/-- At the terminal parameter the comprehension of the sum is E.
The comparison is an isomorphism of bisimplicial sets. -/
def totalIso : Double.Equiv (total I terminal).total I.E :=
  (Telescope.associated (X I) (El I)).trans
    (Telescope.baseComparison I.p (object I)).source

theorem over :
    I.p.comp (totalIso I).hom =
      (object I).hom.comp (Telescope.firstPoint (X I) (El I)) :=
  Hom.ext fun z => ((Telescope.expand (X I) (El I)).app z).property

theorem evaluates {W : Double.{u}} (s : (total I W).Value) :
    (totalIso I).hom.comp (Sec.extend (p := (total I terminal).d.p)
      (a := (total I terminal).name) (Split.forget W)
      ⟨s.map, s.lies.trans (Split.name_pull (fiberOn I terminal).name (Split.forget W))⟩) =
    points I W s := rfl

end SumIso

namespace Morphism
variable {m : Nat} {Γ : Ctx sig 0 m}

abbrev U : Ty sig 0 m := .symbol 0 Point.var (fun i : Fin 0 => Fin.elim0 i)
abbrev atVar (j : Fin m) : Ty sig 0 m := .symbol 1 Point.var (fun _ : Fin 1 => .var j)

def Uform (w : WFContext ground Γ) : IsType ground Γ U :=
  .symbolF (D := Free.slot) rfl w (.id WF.nil) (fun i => Fin.elim0 i)

theorem groundType (r : PSub sig 0 0) (a : TSub sig 0 0 m) :
    Ty.symbol 0 r a = U := by
  have x : r = Point.var := funext fun i => Fin.elim0 i
  have y : a = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
  rw [x,y]

def code (w : WFContext ground Γ) (i : Fin m) (h : Γ.lookup i = U) :
    HasType ground Γ (.var i) U := h ▸ Derivation.var w i

def fiberForm {j : Fin m} (v : HasType ground Γ (.var j) U) : IsType ground Γ (atVar j) := by
  refine .symbolF (D := arity) rfl v.regular.ctx (.id WF.nil) ?_
  intro i
  obtain rfl : i = 0 := Fin.eq_zero i
  have h : inputType arity Point.var (fun _ => .var j : TSub sig 0 1 m) 0 = U :=
    groundType _ _
  rw [h]
  exact v

abbrev codesCtx : Ctx sig 0 2 := (.snoc (.snoc .nil U) U)
abbrev objCtx := codesCtx.snoc (atVar 1)
abbrev fnTy : Ty sig 0 3 := .pi (atVar 2) (atVar 2)
abbrev mapCtx := objCtx.snoc fnTy
abbrev targetSum : Ty sig 0 4 := .sigma U (atVar 0)
abbrev result : Tm sig 0 4 := .pair (.var 2) (.app (.var 0) (.var 1))

def two : WFContext ground codesCtx := (Uform (Uform (.nil WF.nil)).extend).extend
def three : WFContext ground objCtx :=
  (fiberForm (code two 1 (groundType _ _))).extend
def four : WFContext ground mapCtx :=
  (Derivation.piF (fiberForm (code three 2 (groundType _ _)))
    ((fiberForm (code three 1 (groundType _ _))).wk
      (fiberForm (code three 2 (groundType _ _))))).extend

/-- x,y : U, t : El(x), f : El(x) → El(y) ⊢ (y, f t) : Σ U El. -/
def applied : HasType ground mapCtx result targetSum :=
  .pair (Uform four)
    (fiberForm (code (Uform four).extend 0 (groundType _ _)))
    (code four 2 (groundType _ _))
    (.app (.var four 0) (.var four 1))

variable (I : Input.{u}) {W V : Double.{u}} (x y z : Hom W I.X)
abbrev A := I.atMap x
abbrev B := (I.atMap y).pull (A I x).projection
abbrev arrow := (A I x).pi (B I x y)
abbrev body := (B I x y).Value

def classify : body I x y ≃ (arrow I x y).Value where
  toFun := Split.lam
  invFun := applyAt (B I x y).name
  left_inv := piBeta
  right_inv := piEta

variable (t : Sec I.p x) (f : body I x y)

def pairEnv := supply (T := I.baseTy W)
  (supply (T := I.baseTy W) (emptyAt W) ⟨x,rfl⟩) ⟨y,rfl⟩
def elementEnv := supply (T := A I x) (pairEnv I x y) t
def fnEnv := supply (T := arrow I x y) (elementEnv I x y t) (classify I x y f)

theorem legal : Legal (@I.model.table) mapCtx (fnEnv I x y t f) := by
  have a : Legal (@I.model.table) codesCtx (pairEnv I x y) :=
    extendInput (M := I.model) WF.nil
      (extendInput (M := I.model) WF.nil (fun j => Fin.elim0 j)
        (I.baseName _ _ _ WF.nil) _) (I.baseName _ _ _ WF.nil) _
  have b : Legal (@I.model.table) objCtx (elementEnv I x y t) :=
    extendInput (M := I.model) WF.nil a
      (I.familyName _ _ _ WF.nil ⟨x,rfl⟩ (.var _ 1)) _
  refine extendInput (M := I.model) WF.nil b (Named.pi ?_ ?_) _
  · exact I.familyName _ _ _ WF.nil ⟨x,rfl⟩ (.var _ 2)
  · exact I.familyName _ _ _ WF.nil ⟨y.comp (A I x).projection,rfl⟩ (.var _ 2)

def applyTo : Sec I.p y := f.pull (graph t)

theorem read :
    Eval (@I.model.table) (fnEnv I x y t f) result
      ((total I W).elem (pack I (applyTo I x y t f).map)) := by
  let e := fnEnv I x y t f
  have g : Eval (@I.model.table) e (.var 0) ((arrow I x y).elem (Split.lam f)) := .var _ 0
  have a : Eval (@I.model.table) e (.var 1) ((A I x).elem t) := .var _ 1
  have b := Eval.app (T := A I x) (Z := B I x y) g a
  rw [piBeta] at b
  have k : Eval (@I.model.table) e (.var 2) ((I.baseTy W).elem ⟨y,rfl⟩) := .var _ 2
  have r := Eval.pair (T := I.baseTy W) (Z := fiberOn I W) k b
  have q : pack I (applyTo I x y t f).map =
      tuple (b := (fiberOn I W).name) ⟨y,rfl⟩ (applyTo I x y t f) :=
    (points I W).injective rfl
  rw [q]
  exact r

theorem computes :
    ∃ a : (total I W).Value, Eval (@I.model.table) (fnEnv I x y t f) result ((total I W).elem a)
      ∧ points I W a = (applyTo I x y t f).map := by
  have n : Named (@I.model.table) (fnEnv I x y t f) targetSum (total I W) :=
    .sigma (I.baseName _ _ _ WF.nil)
      (I.familyName _ _ _ WF.nil ⟨(I.baseTy W).newest.point,rfl⟩ (.var _ 0))
  obtain ⟨a,r⟩ := Reads.atName ((I.model.result applied).2 (legal I x y t f)) WF.nil
    applied.regular.out n
  have eq := r.agree (read I x y t f) WF.nil
    ((Tagged.Ty.elem_type _ _).trans (Tagged.Ty.elem_type _ _).symm) applied
  have g : a = pack I (applyTo I x y t f).map :=
    Sec.ext (eq_of_heq (Tagged.Elem.mk.inj eq).2)
  exact ⟨a,r,congrArg (points I W) g⟩

def displayMap : Hom (A I x).total (A I y).total :=
  Sec.extend (A I x).projection f

def identity : body I x x := Sec.var _ _
def compose (g : body I y z) : body I x z := g.pull (displayMap I x y f)
def changeBase (u : Hom V W) : body I (x.comp u) (y.comp u) := f.pull (Split.lift I.p x u)

theorem identityMap : displayMap I x x (identity I x) = .id _ := rfl
theorem composition (g : body I y z) :
    displayMap I x z (compose I x y z f g) =
    (displayMap I y z g).comp (displayMap I x y f) := rfl

theorem natural (u : Hom V W) :
    (Split.lift I.p y u).comp (displayMap I _ _ (changeBase I x y f u)) =
    (displayMap I x y f).comp (Split.lift I.p x u) := rfl

theorem action (u : Hom V W) :
    applyTo I _ _ (t.pull u) (changeBase I x y f u) = (applyTo I x y t f).pull u := rfl

theorem arrowPull (u : Hom V W) :
    Naturality.piPull (A I x) (B I x y) (classify I x y f) u =
      classify I _ _ (changeBase I x y f u) :=
  Sec.ext (lam_natural f u).symm

end Morphism
end
end RSTT.Simplicial.Split.Groth
