import SegalParameter.Read

/-!
# The free nullary type and the ordinary HCFP Segal-space predicate

The parameter contributes its display, with no chosen section. The
interpretation of isSegal is pulled from the syntax by the same reader as
the two proofs. Only the free generator is matched to the external input.
-/
namespace RSTT.Simplicial.Split.Parameter.Free
open Transfer Double Families Ordinary Descent Classifying Transfer.Reedy OpenCore
open LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

abbrev slot : Arity sig := ⟨0,0,CubeCtx.empty,[],.nil⟩
abbrev T := RSTT.Language.mk theory [slot]
def valid : T.Valid := .snoc (.bare theory) (.nil WF.nil)
theorem found : T.entries[0]? = some slot := rfl
abbrev Γ : Context T := Declaration.context valid found
abbrev X : Ty sig 0 0 := .symbol 0 Point.var Tm.var

/-- The generic instance of symbol formation has no input obligations. -/
def formation : IsType Γ.base Γ.tel X := Ordinary.generic valid found

/-- The pair includes the actual primitive derivations at the free slot. -/
def proofs := Segal.theorem55 formation

variable {D : Coordinates T Split.model.{u}} {E W : Double.{u}}
  {h : IsReedyFibrant (obj E)}

/-- Match just the display chosen for X. All names into its parameter
object are forced because the chosen display is over the terminal object. -/
def Assigned (D : Coordinates T Split.model.{u}) (h : IsReedyFibrant (obj E)) :=
  Family.d (D.assign valid found) = (constant h).d

theorem intoTerminal (s t : Double.Hom W terminal.{u}) : s = t :=
  Double.Hom.ext fun _ => (show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _

theorem uniqueName (A : TypeOver W) (p : A.d = (constant h).d) :
    A = (constant h).pull (Split.forget W) := by
  cases A with
  | mk d s =>
    change d = _ at p
    subst d
    apply congrArg (Family.mk (constant h).d)
    exact intoTerminal _ _

theorem assignedAt (u : Assigned D h) (g : Double.Hom W (D.obj Γ)) :
    family (Γ := Γ) (D := D) formation g = (constant h).pull (Split.forget W) :=
  uniqueName _ u

/-- The external assignment already fixes the display at every occurrence
of the nullary symbol, including occurrences in nonempty contexts. -/
theorem occurrence (L : D.Basic) (u : Assigned D h) {Δ : Context T}
    (f : Classifying.Arrow Δ Γ) :
    D.ty (Declaration.application valid found f) =
      Family.pull (constant h) (Split.forget (D.obj Δ)) := by
  rw [← L.apply_symbol valid found f]
  exact uniqueName _ u

/-- An input for the empty point context determines an input for the empty
ordinary telescope by the null-context part of Basic. -/
def point (L : D.Basic) (p : Double.Hom terminal (D.base.ob Γ.base)) :
    Double.Hom terminal (D.obj Γ) :=
  (L.nil Γ.base WF.nil p).choose

/-- A concrete empty assignment for readers using the existing point geometry. -/
def empty : Double.Hom terminal.{u} (Geometry.base.{u} (arityBase theory.bare slot)) where
  app z := ⟨z,Fin.elim0,fun i => Fin.elim0 i,fun _ e => nomatch e⟩
  nat _ _ _ := Prod.ext rfl (Subtype.ext (funext fun i => Fin.elim0 i))

def input (L : D.Basic) (e : D.base.ob Γ.base = Geometry.base (arityBase theory.bare slot)) :
    Double.Hom terminal (D.obj Γ) :=
  point L (e.symm ▸ empty)

variable (g : Double.Hom terminal (D.obj Γ))

def predicate (D : Coordinates T Split.model.{u}) (g : Double.Hom terminal (D.obj Γ)) :=
  family (Γ := Γ) (D := D) (Segal.segalForm formation) g

def restriction (D : Coordinates T Split.model.{u}) (g : Double.Hom terminal (D.obj Γ)) :=
  test (family (Γ := Γ) (D := D) formation g) horn₂₁InSimplex

theorem external (u : Assigned D h) :
    Nonempty (restriction D g).Value ↔ IsSegalSpace (obj E) := by
  have e : family (Γ := Γ) (D := D) formation g = constant h :=
    (assignedAt u g).trans (congrArg (Family.mk (constant h).d)
      (intoTerminal _ _))
  unfold restriction
  rw [e]
  exact tested h

theorem segalSpace (L : D.Basic) (H : Constructors Γ.base L)
    (beta : Beta Γ.base D) (u : Assigned D h) :
    Nonempty (predicate D g).Value ↔ IsSegalSpace (obj E) :=
  (comparison (Γ := Γ) L formation g H beta).trans (external g u)

variable (L : D.Equations)

private def atName {A B : TypeOver W} (e : A = B) (x : A.Value) : B.Value := e ▸ x

/-- Apply the realization to precisely the two free primitive proofs. -/
def interpreted (H : Constructors Γ.base L.toBasic) :
    (arrow (predicate D g) (restriction D g)).Value ×
      (arrow (restriction D g) (predicate D g)).Value :=
  let c := classifiers (Γ := Γ) L.toBasic formation g H (beta_of_equations L)
  (atName c.1 (through (Γ := Γ) L proofs.1 g),
   atName c.2 (through (Γ := Γ) L proofs.2 g))

theorem recover (H : Constructors Γ.base L.toBasic) :
    interpreted g L H =
      directions (Γ := Γ) L.toBasic formation g H (beta_of_equations L) := by
  let c := classifiers (Γ := Γ) L.toBasic formation g H (beta_of_equations L)
  exact Prod.ext
    (congrArg (atName c.1) (read_through (Γ := Γ) L proofs.1 g))
    (congrArg (atName c.2) (read_through (Γ := Γ) L proofs.2 g))

/-- Both implications pass through the quotient classifier and its action
on the primitive derivations. Neither requires an input element of E. -/
theorem viaRealization (H : Constructors Γ.base L.toBasic) (u : Assigned D h) :
    Nonempty (predicate D g).Value ↔ IsSegalSpace (obj E) :=
  let m := interpreted g L H
  let k := external g u
  ⟨fun ⟨x⟩ => k.mp ⟨act m.1 x⟩,
   fun y => (k.mpr y).elim fun a => ⟨act m.2 a⟩⟩

end
end RSTT.Simplicial.Split.Parameter.Free
