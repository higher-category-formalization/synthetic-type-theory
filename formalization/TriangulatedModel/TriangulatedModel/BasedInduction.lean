import TriangulatedModel.BasedPaths

/-! # Based induction on the endpoint and path telescope -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (a : A.Value)
    (M : Family (A.dependent a).total) (d : (M.pull (A.atRefl a)).Value)

def genericCase :
    ((M.pull (A.basedIso a).inv).pull ((A.based a).start A.d.constantPath)).Value :=
  ⟨(A.based a).firstProjection A.d.constantPath ≫ d.val,by
    have w : d.val ≫ M.d.p = A.atRefl a ≫ M.name := d.2
    change (_ ≫ _) ≫ M.d.p =
      (A.based a).start A.d.constantPath ≫ (A.basedIso a).inv ≫ M.name
    rw [Category.assoc,w,constantPath_assoc]⟩

abbrev basedResult :=
  (A.based a).eliminate A.d.constantPath (M.pull (A.basedIso a).inv) (A.genericCase a M d)

def basedJ : M.Value :=
  ⟨(A.basedIso a).hom ≫ (A.basedResult a M d).val,by
    have e : (A.basedResult a M d).val ≫ M.d.p = (A.basedIso a).inv ≫ M.name :=
      (A.basedResult a M d).2
    change (_ ≫ _) ≫ M.d.p = M.name
    rw [Category.assoc,e,Iso.hom_inv_id_assoc]⟩

theorem basedJ_beta : substitute (A.basedJ a M d) (A.atRefl a) = d := by
  let B := A.based a
  let R := A.d.constantPath
  let e : Γ ⟶ pullback B.name R.p := pullback.lift (𝟙 Γ) a.val
    ((Category.id_comp a.val).trans (Category.comp_id a.val).symm)
  have w : e ≫ B.firstProjection R = 𝟙 _ := pullback.lift_fst _ _ _
  have h : e ≫ B.start R ≫ (A.basedIso a).inv = A.atRefl a := by
    rw [constantPath,← Category.assoc,w,Category.id_comp]
  have k : B.start R ≫ (A.basedResult a M d).val = B.firstProjection R ≫ d.val :=
    congrArg Subtype.val (B.eliminate_beta R _ (A.genericCase a M d))
  apply Subtype.ext
  change A.atRefl a ≫ (A.basedIso a).hom ≫ (A.basedResult a M d).val = d.val
  refine (congrArg (· ≫ (A.basedIso a).hom ≫ (A.basedResult a M d).val) h.symm).trans ?_
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,k,← Category.assoc,w,
    Category.id_comp]

def ind (b : A.Value) (p : (A.identity a b).Value) :
    (M.pull (A.double a b p)).Value := substitute (A.basedJ a M d) _

theorem ind_beta : A.ind a M d a (A.refl a) = d := A.basedJ_beta a M d

variable (f : Δ ⟶ Γ)

def basedLift : ((A.pull f).dependent (substitute a f)).total ⟶ (A.dependent a).total :=
  ((A.pull f).basedIso (substitute a f)).hom ≫ (A.based a).lift f ≫ (A.basedIso a).inv

@[reassoc] theorem basedLift_coord :
    A.basedLift a f ≫ (A.dependent a).coord =
      ((A.pull f).dependent (substitute a f)).coord := by
  rw [basedLift,← basedIso_coord,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,lift_coord]
  exact (A.pull f).basedIso_coord _

@[reassoc] theorem basedLift_drop :
    A.basedLift a f ≫ A.drop a = (A.pull f).drop (substitute a f) ≫ f := by
  rw [basedLift,← basedIso_proj,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,lift_projection]
  exact ((A.pull f).basedIso_proj_assoc _ _)

theorem basedLift_square :
    IsPullback (A.basedLift a f) ((A.pull f).drop (substitute a f)) (A.drop a) f := by
  refine IsPullback.of_right ?_ (A.basedLift_drop a f) (A.dep_square a)
  rw [basedLift_coord]
  exact (A.pull f).dep_square _

def pathChange (b : A.Value) (p : (A.identity a b).Value) :
    ((A.pull f).identity (substitute a f) (substitute b f)).Value :=
  ⟨f ≫ p.val,by
    change (_ ≫ _) ≫ (A.identity a b).d.p = _
    rw [Category.assoc,p.2]
    exact (eq_of_heq (Family.mk.inj (A.identity_pull a b f)).2).symm⟩

theorem double_lift (b : A.Value) (p : (A.identity a b).Value) :
    (A.pull f).double (substitute a f) (substitute b f) (A.pathChange a f b p) ≫ A.basedLift a f =
      f ≫ A.double a b p := by
  apply (A.dep_square a).hom_ext
  · rw [Category.assoc,basedLift_coord,double_coord,Category.assoc,double_coord]; rfl
  · rw [Category.assoc,basedLift_drop,← Category.assoc,double_drop,Category.id_comp,Category.assoc,double_drop,Category.comp_id]

theorem basedLift_refl :
    (A.pull f).atRefl (substitute a f) ≫ A.basedLift a f = f ≫ A.atRefl a := by
  exact A.double_lift a f a (A.refl a)

def basedCase :
    ((M.pull (A.basedLift a f)).pull ((A.pull f).atRefl (substitute a f))).Value :=
  ⟨f ≫ d.val,by
    have e : d.val ≫ M.d.p = A.atRefl a ≫ M.name := d.2
    change (_ ≫ _) ≫ M.d.p = _ ≫ A.basedLift a f ≫ M.name
    rw [Category.assoc,e,← Category.assoc _ (A.basedLift a f),basedLift_refl,Category.assoc]⟩

end RSTT.Triangulated.Context.Family
