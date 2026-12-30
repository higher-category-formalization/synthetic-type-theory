import TriangulatedModel.PathTerms

/-!
# Path induction on the three-variable telescope

The telescope of x, y and a proof of x = y represents the same
context as the universal path family. The comparison is an isomorphism
of contexts over the original context. We use it to transport the
dependent eliminator and its computation rule.
-/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {Γ Δ : Cubes.{u}} (A : Family Γ)

abbrev again := A.pull A.projection
abbrev third := A.again.pull A.again.projection
abbrev proofType := A.third.identity (substitute A.var A.again.projection) A.again.var

theorem boundary_left :
    A.proofType.name ≫ Identity.left A.d.p = A.again.projection ≫ A.coord :=
  pullback.lift_fst _ _ _

theorem boundary_right : A.proofType.name ≫ Identity.right A.d.p = A.again.coord :=
  pullback.lift_snd _ _ _

theorem boundary_square :
    IsPullback A.proofType.name A.again.projection (Identity.left A.d.p) A.coord := by
  refine IsPullback.of_right ?_ A.boundary_left (IsPullback.of_hasPullback A.d.p A.d.p).flip
  change IsPullback (A.proofType.name ≫ Identity.right A.d.p) _ _ _
  rw [boundary_right,A.square.w]
  exact A.again.square

abbrev forgetPath := A.proofType.projection ≫ A.again.projection ≫ A.projection

theorem path_square : IsPullback A.proofType.coord A.forgetPath A.d.paths.p A.name := by
  have e := A.proofType.square.paste_vert (A.boundary_square.paste_vert A.square)
  change IsPullback A.proofType.coord A.forgetPath
    (Identity.eval A.d.p ≫ Identity.left A.d.p ≫ A.d.p) A.name at e
  rw [← Category.assoc] at e
  exact e

def pathIso : A.proofType.total ≅ A.paths.total := A.path_square.flip.isoPullback

@[reassoc] theorem pathIso_projection :
    A.pathIso.hom ≫ A.paths.projection = A.forgetPath := A.path_square.flip.isoPullback_hom_fst

@[reassoc] theorem pathIso_coord :
    A.pathIso.hom ≫ A.paths.coord = A.proofType.coord := A.path_square.flip.isoPullback_hom_snd

def reflexivity : A.total ⟶ A.proofType.total := A.diagonal ≫ A.pathIso.inv

theorem reflexivity_coord :
    A.reflexivity ≫ A.proofType.coord = A.coord ≫ Identity.refl A.d.p := by
  rw [reflexivity,← pathIso_coord,Category.assoc,Iso.inv_hom_id_assoc]
  exact A.paths.start_snd A.d.diagonal

theorem reflexivity_first :
    A.reflexivity ≫ A.proofType.projection ≫ A.again.projection = 𝟙 _ := by
  apply A.square.hom_ext
  · rw [Category.assoc,Category.assoc,← boundary_left,← Category.assoc A.proofType.projection,
      ← A.proofType.square.w]
    change A.reflexivity ≫ A.proofType.coord ≫ Identity.eval A.d.p ≫ Identity.left A.d.p = _
    rw [← Category.assoc,reflexivity_coord,Category.assoc,← Category.assoc (Identity.refl _),
      Identity.refl_over,Identity.diagonal_left,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,Category.assoc]
    change A.reflexivity ≫ A.forgetPath = _
    rw [reflexivity,← pathIso_projection,Category.assoc,Iso.inv_hom_id_assoc,Category.id_comp]
    exact A.paths.start_fst A.d.diagonal

variable (M : Family A.proofType.total) (d : (M.pull A.reflexivity).Value)

def branch : ((M.pull A.pathIso.inv).pull A.diagonal).Value :=
  ⟨d.val,d.2.trans (Category.assoc _ _ _)⟩

def induction : M.Value :=
  ⟨A.pathIso.hom ≫ (A.J (M.pull A.pathIso.inv) (A.branch M d)).val,by
    have e := (A.J (M.pull A.pathIso.inv) (A.branch M d)).2
    change (_ ≫ _) ≫ (M.pull A.pathIso.inv).d.p = _
    rw [Category.assoc,e]
    exact A.pathIso.hom_inv_id_assoc _⟩

theorem induction_beta : substitute (A.induction M d) A.reflexivity = d := by
  apply Subtype.ext
  change (A.diagonal ≫ A.pathIso.inv) ≫ A.pathIso.hom ≫
    (A.J (M.pull A.pathIso.inv) (A.branch M d)).val = d.val
  rw [Category.assoc,Iso.inv_hom_id_assoc]
  exact congrArg Subtype.val (A.J_beta _ (A.branch M d))

variable (f : Δ ⟶ Γ)

def pathLift : (A.pull f).proofType.total ⟶ A.proofType.total :=
  (A.pull f).pathIso.hom ≫ A.paths.lift f ≫ A.pathIso.inv

theorem pathLift_refl :
    (A.pull f).reflexivity ≫ A.pathLift f = A.lift f ≫ A.reflexivity := by
  have e : (A.pull f).diagonal ≫ A.paths.lift f = A.lift f ≫ A.diagonal :=
    (A.paths.branchLift_start A.d.diagonal f).symm
  rw [reflexivity,pathLift,Category.assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc,e,Category.assoc,reflexivity]

@[reassoc] theorem pathLift_coord :
    A.pathLift f ≫ A.proofType.coord = (A.pull f).proofType.coord := by
  rw [pathLift,Category.assoc,Category.assoc,← A.pathIso_coord,Iso.inv_hom_id_assoc,lift_coord]
  exact (A.pull f).pathIso_coord

theorem pathLift_square :
    IsPullback (A.pathLift f) (A.pull f).forgetPath A.forgetPath f := by
  have w : A.pathLift f ≫ A.forgetPath = (A.pull f).forgetPath ≫ f := by
    rw [pathLift,Category.assoc,Category.assoc,← A.pathIso_projection,Iso.inv_hom_id_assoc,
      lift_projection,← Category.assoc]
    exact congrArg (· ≫ f) (A.pull f).pathIso_projection
  refine IsPullback.of_right ?_ w A.path_square
  rw [pathLift_coord]
  exact (A.pull f).path_square

def inductionBranch : ((M.pull (A.pathLift f)).pull (A.pull f).reflexivity).Value :=
  ⟨A.lift f ≫ d.val,by
    have e : d.val ≫ M.d.p = A.reflexivity ≫ M.name := d.2
    change (_ ≫ _) ≫ M.d.p = (A.pull f).reflexivity ≫ A.pathLift f ≫ M.name
    rw [Category.assoc,e,← Category.assoc _ (A.pathLift f),pathLift_refl,Category.assoc]⟩

private theorem J_same (T : Display.{u}) (x y : A.paths.total ⟶ T.V)
    (h : x = y) (u : ((mk T x).pull A.diagonal).Value)
    (v : ((mk T y).pull A.diagonal).Value) (e : u.val = v.val) :
    (A.J (mk T x) u).val = (A.J (mk T y) v).val := by
  subst y
  rw [Subtype.ext e]

theorem induction_pull :
    (A.pull f).induction (M.pull (A.pathLift f)) (A.inductionBranch M d f) =
      substitute (A.induction M d) (A.pathLift f) := by
  have w : (A.pull f).pathIso.inv ≫ A.pathLift f ≫ M.name =
      A.paths.lift f ≫ A.pathIso.inv ≫ M.name := by
    rw [pathLift,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  have e := (A.pull f).J_same M.d _ _ w
    ((A.pull f).branch (M.pull (A.pathLift f)) (A.inductionBranch M d f))
    (A.paths.branchPull A.d.diagonal (M.pull A.pathIso.inv) (A.branch M d) f) rfl
  have h := congrArg Subtype.val (A.J_pull (M.pull A.pathIso.inv) (A.branch M d) f)
  have k := e.trans h
  apply Subtype.ext
  refine (congrArg ((A.pull f).pathIso.hom ≫ ·) k).trans ?_
  change (A.pull f).pathIso.hom ≫ A.paths.lift f ≫ (A.J (M.pull A.pathIso.inv) (A.branch M d)).val =
    A.pathLift f ≫ A.pathIso.hom ≫ (A.J (M.pull A.pathIso.inv) (A.branch M d)).val
  rw [pathLift,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]

end RSTT.Triangulated.Context.Family
