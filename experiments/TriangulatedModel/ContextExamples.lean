import TriangulatedModel.CodeTerms
import TriangulatedModel.SortComparison
import TriangulatedModel.BoundaryComparison
import TriangulatedModel.RestrictionTerm

/-! Client checks for dependent terms, telescope change and universe levels. -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Client
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section
variable {Γ Δ Θ : Cubes.{u}} (A : Family Γ) (f : Δ ⟶ Γ) (g : Θ ⟶ Δ)

def identity : (A.pi A.again).Value := A.lam A.again A.var

example (x : A.Value) : (A.app A.again (identity A) x).val = x.val := by
  rw [identity,Family.app_beta]
  exact A.graph_coord x

def duplicate : (A.pi (A.again.sigma A.again.again)).Value :=
  A.lam _ (A.again.pack A.again.again A.var
    ⟨A.var.val,by
      change _ ≫ A.again.d.p = A.again.graph A.var ≫ A.again.projection ≫ A.again.name
      rw [Family.graph_projection_assoc]; exact A.var.2⟩)

example (x : A.Value) :
    (A.app (A.again.sigma A.again.again) (duplicate A) x).val ≫
      A.again.d.output A.again.again.d ≫ A.again.d.coord A.again.again.d = x.val := by
  rw [duplicate,Family.app_beta]
  dsimp only [substitute]
  rw [Category.assoc,Family.pack_input_assoc,Family.input_snd,Family.graph_coord]
  exact A.graph_coord x

def reflFunction : (A.pi (A.again.identity A.var A.var)).Value :=
  A.lam _ (A.again.refl A.var)

example (x : A.Value) :
    (A.app _ (reflFunction A) x).val = (A.refl x).val := by
  rw [reflFunction,Family.app_beta]
  change A.graph x ≫ A.coord ≫ Identity.refl A.d.p = x.val ≫ Identity.refl A.d.p
  rw [Family.graph_coord_assoc]

example (M : Family A.proofType.total) (d : (M.pull A.reflexivity).Value) :
    substitute (substitute (A.induction M d) (A.pathLift f)) (A.pull f).reflexivity =
      A.inductionBranch M d f := by
  rw [← A.induction_pull]
  exact (A.pull f).induction_beta _ _

example {Ξ : Cubes.{u}} (S : model.Tel Γ Ξ) : S.rebase (g ≫ f) = (S.rebase f).again g :=
  S.rebase_comp f g

example :
    IsPullback ((A.pull f).lift g ≫ A.lift f) ((A.pull f).pull g).projection A.projection
      (g ≫ f) :=
  ((A.pull f).lift_square g).paste_horiz (A.lift_square f)

end

section
variable {Γ Δ : Cubes.{u+1}} (a : (universeType Γ).Value)
    (b : (universeType (decode a).total).Value)

example (t : (decode b).Value) : (decode (Code.pi a b)).Value :=
  (Code.piTerms a b).symm t

example (s : (decode a).Value) : (decode (Code.identity a s s)).Value :=
  (Code.identityTerms a s s).symm ((decode a).refl s)

example (s : (decode a).Value) (t : ((decode b).pull ((decode a).graph s)).Value) :
    (decode (Code.sigma a b)).Value :=
  (Code.sigmaTerms a b).symm ((decode a).pack (decode b) s t)

example (f : Δ ⟶ Γ) :
    decode (Code.pi (change a f) (change b ((decode a).lift f))) =
      (decode (Code.pi a b)).pull f := by
  rw [Code.pi_pull,decode_pull]

end
section
open LICS ModeAction
variable {Γ Δ : Cubes.{u}} (A : Family ((lock .flat).obj Γ)) (f : Δ ⟶ Γ)

example (x : (Locked.subst .flat A f).Value) :
    (lock .op).map (Locked.pair .flat A f x) ≫
        (Locked.access .flat A (Mode.bottom .op)).val =
      (key (Mode.bottom .op)).app Δ ≫ x.val :=
  Locked.access_pair _ _ _ _ _

example : key.{u} (Mode.top .op) ≫ key (Mode.bottom .op) =
    key (Mode.top .plain) ≫ key (Mode.bottom .plain) := by
  rw [← key_comp,← key_comp]
end
section
open LICS ModeAction Locked
variable {Γ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ)) (R : Factor μ A)

abbrev returnType := boxAt μ (subst μ A (projection μ A)) R

def boxFunction : (pi μ A (returnType μ A R)).Value :=
  lam μ A _ (introAt μ (subst μ A (projection μ A)) R (newest μ A))

example (a : A.Value) :
    (app μ A _ (boxFunction μ A R) a).val = (introAt μ A R a).val := by
  rw [boxFunction,app_beta]
  change graph μ A a ≫ (adj μ).homEquiv _ A.d.E (newest μ A).val ≫ R.i.left =
    (adj μ).homEquiv _ A.d.E a.val ≫ R.i.left
  rw [← Category.assoc,← Adjunction.homEquiv_naturality_left,graph_newest]
end

section
open ModeAction Locked
variable {Γ : Cubes.{u}} (A : Family ((lock .flat).obj ((lock .op).obj Γ)))
    (R : Factor .flat A) (M : Family (target .op .flat A R))
    (b : (M.pull (branch .op .flat A R)).Value)

example (a : A.Value) :
    (letMod .op .flat A R M b (introAt .flat A R a)).val =
      introGraph .op .flat A a ≫ b.val := letMod_beta _ _ _ _ _ _ _

example :
    pair .op _ (first .op .flat A) (branchTerm .op .flat A R) ≫
      (eliminate .op .flat A R M b).val = b.val := by
  rw [← branch_pair]
  exact congrArg Subtype.val (eliminate_beta .op .flat A R M b)
end
section
open LICS ModeAction Locked Scope
variable (μ : Mode)

theorem introFunction :
    ∃ v, Computes Scope.empty.{u} (.ap μ (.lam μ .one (.intro μ (.var 0))) .star)
      (.intro μ .star) (.box μ .one) v := by
  let A := unitType ((lock μ).obj (⊤_ Cubes.{u}))
  let B := Locked.subst μ A (projection μ A)
  let R := Modal.factor (ModeAction.read μ) A.d.p
  have k := Scope.Elab.proj Scope.empty.{u} μ .one A
  have e : Scope.Elab (.ty ((Scope.empty.{u}.snoc μ .one A).locked μ) .one B) :=
    Scope.Elab.subTy (k.under μ) Scope.Elab.one
  exact ⟨_,Scope.Elab.beta (μ := μ) (A := A) (a := .one)
    Scope.Elab.one (Scope.Elab.box (A := B) R e)
    (Scope.Elab.intro (A := B) R (Scope.Elab.last _ _ _ _)) Scope.Elab.star⟩

theorem letUnderOpposite :
    ∃ v, Computes Scope.empty.{u} (.letMod .op .flat .one (.intro .flat .star) .star)
      .star .one v := by
  let A := unitType ((lock .flat).obj ((lock .op).obj (⊤_ Cubes.{u})))
  let R := Modal.factor (ModeAction.read .flat) A.d.p
  have br := Scope.Elab.branch Scope.empty.{u} .op .flat .one A R
  let M := unitType (target .op .flat A R)
  have d := Scope.Elab.subTm br Scope.Elab.star
  exact ⟨_,Scope.Elab.letBeta (ν := .op) (μ := .flat) (A := A) (R := R)
    (M := M) (a := .one) (c := .one) (x := .star) (y := .star)
    Scope.Elab.one Scope.Elab.one d Scope.Elab.star⟩
end
section
open Scope LICS

theorem doubleRefl :
    ∃ v, Computes Scope.empty.{u} (.ind .one .star .star (.refl .star)) .star .one v := by
  let A := unitType (⊤_ Cubes.{u})
  let t := unitTerm (⊤_ Cubes.{u})
  have k := Scope.Elab.double (G := Scope.empty.{u}) (a := .one) (x := .star)
    (y := .star) (z := .refl .star) (A := A) (t := t) (v := t) (p := A.refl t)
    Scope.Elab.star (Scope.Elab.refl Scope.Elab.one Scope.Elab.star)
  have d := Scope.Elab.subTm k Scope.Elab.star
  exact ⟨_,Scope.Elab.indBeta (m := .one) (z := .star) (M := unitType _)
    Scope.Elab.one Scope.Elab.star Scope.Elab.one d⟩

theorem pairProjection :
    ∃ v, Computes Scope.empty.{u} (.snd (.pair .star .star)) .star .one v := by
  have k := Scope.Elab.plainSingle (G := Scope.empty.{u}) Scope.Elab.star
  have d := Scope.Elab.subTm k Scope.Elab.star
  exact ⟨_,Scope.Elab.sndBeta (c := .one) (C := unitType _) (y := .star)
    Scope.Elab.one Scope.Elab.one Scope.Elab.star d⟩
end
section
variable {X : Cubes.{u+1}} (A : Family X) (C : Family A.total)
    (m : (A.sigma C).classifiers.Value) (d : (A.splitType C m).Value)

example (x : A.Value) (y : (C.pull (A.graph x)).Value) :
    (A.curriedSplit C m (A.pack C x y) d).val =
      C.pair (A.graph x) y ≫ (C.body _ (A.body _ d)).val :=
  A.curriedSplit_beta C m x y d

example (x : A.Value) :
    substitute (A.evaluateInd x (A.indTerm x)) ((A.withBranch x).atRefl (A.fixedPoint' x)) =
      A.genericBranch x := A.indTerm_beta x
end

section
open FlatParameters
example : Valid (Russell.pointed Env.empty) ∧
    Judges (Russell.pointed Env.empty) (.two (.ind 0) (.var 1) (.var 0))
      (indType 0 (.var 1) (.var 0)) :=
  ⟨(Russell.Elab.pointed (Russell.Elab.empty.{u})).forget,
    (Russell.Elab.induction (g := Env.empty) Scope.empty.{u+1}).forget⟩

example : Judges (Env.empty.bind (.univ 0)) (.bind .lam (.var 0) (.var 0))
    ((.var 0 : TT.Expr).fn (.var 0)) :=
  (Russell.Elab.variableType (g := Env.empty) Scope.empty.{u+1}).identity.forget
end

section
open FlatParameters
variable {X Y : Cubes.{u+1}} (s t : (universeType X).Value) (f : Y ⟶ X)

example : (Ua.idToEquiv (change s f) (change t f)).val = f ≫ (Ua.idToEquiv s t).val :=
  Ua.pull_idToEquiv s t f

example : (Ua.ua (change s f) (change t f)).val = f ≫ (Ua.ua s t).val :=
  Ua.pull_ua s t f

example :
    ((Ua.equality s s).app _ (Ua.idToEquiv s s) ((universeType X).refl s)).val ≫
      Universe.Equivalences.witness = s.val ≫ Universe.Maps.name :=
  Ua.compute_map s

example : Judges (Russell.twoTypes Env.empty) (.two .ua (.var 1) (.var 0))
    (axiom1 0 (.var 1) (.var 0)) :=
  (Russell.Elab.openUa (g := Env.empty) Scope.empty.{u+1}).forget

example : Conv (.two .app (idToEquiv 0 (.var 0) (.var 0)) (.one .refl (.var 0)))
    (Canonical.identityAt 0 (.var 0)) :=
  (Russell.Elab.variableCode (g := Env.empty) Scope.empty.{u+1}).pathBeta.2.1
end

section
open FlatParameters
variable {X : Cubes.{u+1}} (i j : X ⟶ interval)

example : A2.apply (X := X) (A2.meaning X .meet trivial).term i j = A2.meet i j :=
  A2.meet_read X i j

example : Nonempty (A2.Le i j).Value ↔ A2.Below i j := A2.order i j

example : Judges Env.empty (TT.simplex 0) (.univ 0) :=
  (Russell.Elab.simplex (g := Env.empty) Scope.empty.{u+1}).forget

example (G : Scope.Frame Env.empty X) : Judges Env.empty (.basic .intervalSet)
    (TT.basicType .intervalSet 0) :=
  (Russell.Elab.basic (G := G) .intervalSet trivial).forget

example (G : Scope.Frame Env.empty X) : Judges Env.empty (.basic (.emptyElim 0))
    (TT.basicType (.emptyElim 0) 0) :=
  (Russell.Elab.basic (G := G) (.emptyElim 0) rfl).forget
end

section
open FlatParameters
variable {X : Cubes.{u+1}} {g : Env} (G : Scope.Frame g X)

example : ∃! t, A2.Reads (g := (g.bind Russell.rawI).bind Russell.rawI) (Russell.axes G)
    (.var 1) (.var 0) (A2.left X) (A2.right X) t :=
  A2.reads_unique (Russell.Elab.axisLeft G) (Russell.Elab.axisRight G)

example (s : (A2.triangle X).Value) :
    A2.output ((A2.triangle X).graph s ≫ A2.topMap X)
      ((A2.triangle X).graph s ≫ A2.bottomMap X) = (A2.triangle X).graph s :=
  A2.returns _ ((A2.triangle X).graph_projection s)

example : Judges g Triangle.retraction
    (.bind .pi Triangle.shape (.two .ident (.var 0) (Triangle.sortAt (.var 0)))) :=
  (A2.comparison G).2.1
end

section
open A2 A2.Restriction MonoidalCategory
variable {X : Cubes.{u}} (A : Family (A2.first X)) (t : (triangleType A).Value)

example : (A2.triangle X).total ≅ X ⊗ twoSimplex := simplexIso X

example : opened A t ≫ (pathType A).coord = (path A t).val :=
  (common_computation A t FlatParameters.Env.empty).2.2.1

example : opened A t ≫ (pathType A).coord =
    (start A (sideSection A t)).val ≫ Identity.refl A.d.p := common_refl A t

example : ((triangleType A).app (A2.Restriction.output A) (restriction A) t).val = (toBoundary A t).val :=
  A2.Restriction.beta A t

variable {Y : Cubes.{u}} (f : Y ⟶ X)

example : (toBoundary (reindex A f) (A2.Restriction.change A f t)).val = f ≫ (toBoundary A t).val :=
  toBoundary_subst A f t

example : (restriction (reindex A f)).val = f ≫ (restriction A).val :=
  eq_of_heq (Element.mk.inj (restriction_pull A f)).2
end
end RSTT.Triangulated.Context.Client
