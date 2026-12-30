import SimplicialSound.Program

/-!
# RS 5.21 on sections with specified boundary

Both arrows operate on strict lifts, allowing an arbitrary diagram on
the horn in any parameter context. The interpreted composite equation
is independent of any Segal or extensionality assumption.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

open Diagrams

abbrev spine (k : Split.Side) := hornInSimplex 3 k.index

def forward (k : Split.Side) :
    Program (spine k) k.inc (Tm.lam (sectionMap (n := n) (m := m+1) k (.var 0))) where
  tree := sixTree k
  full := fullPlan k
  rim := rimPlan k
  raw := by rw [lambda,body,sixTree,tree_change]; rfl

def reverse (k : Split.Side) :
    Program k.inc (spine k) (Tm.lam (Split.pull (n := n) (m := m+1) k (.var 0))) where
  tree := backTree k
  full := backPlan k
  rim := rimBackPlan k
  raw := by rw [lambda,body,backTree,change,diag_change]; rfl

/-- A typed realization certificate in the precise ambient context.
Its index f is shared by the syntax derivation and the interpreter. -/
structure Checked (B : Base theory n) (Γ : Ctx sig n m)
    {C K : Shape I} {F L : Shape J}
    (src : Shape.Inclusion theory F L) (dst : Shape.Inclusion theory C K)
    (A : Ty sig n m) (a b : Tm sig (n+1) m) (f : Tm sig n m) where
  program : Program src dst f
  typed : HasType B Γ f ((Ty.ext F L (A.ps .weaken) a).arrow (.ext C K (A.ps .weaken) b))

def forwardChecked (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) :
    Checked B Γ (spine k) k.inc A h.openSection (Split.hat k h)
      (.lam (sectionMap k (.var 0))) :=
  ⟨forward k, (Split.retract c d).inclusion⟩

def reverseChecked (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) :
    Checked B Γ k.inc (spine k) A (Split.hat k h) h.openSection
      (.lam (Split.pull k (.var 0))) :=
  ⟨reverse k, (Split.retract c d).retraction⟩

abbrev Boundary (k : Split.Side) (W X : Double) := Hom W (Double.power (geo k.rim) X)

/-- The prescribed diagram on the union is the evaluation of the rim
tree, using the same branches as the section. -/
def hat (k : Split.Side) (b : Boundary k W X) :=
  pre (rimPlan k) b

theorem hat_map (k : Split.Side) (b : Boundary k W X) :
    hat k b = (restrict (rimCut k) X).comp b := pre_map _ _

abbrev small (k : Split.Side) (b : Boundary k W X) := Fill (embed (spine k)) b

abbrev big (k : Split.Side) (b : Boundary k W X) := Fill (embed k.inc) (hat k b)

variable {b : Boundary k W X}

theorem hat_pull (b : Boundary k W X) (e : Hom V W) :
    hat k (b.comp e) = (hat k b).comp e := pre_natural _ _ _

theorem hat_diag (b : Boundary k W X) :
    pre (rimBackPlan k) (hat k b) = b := by
  rw [pre_map, hat_map]
  apply Hom.ext
  intro i j x
  apply Hom.ext
  intro u v y
  exact congrArg (b.app x).app (Prod.ext rfl (Hom.at (cut_rim_diagonal k) y.2))

def up (t : small k b) : big k b :=
  (forward (n := 0) (m := 0) k).applyTo rfl t

def down (t : big k b) : small k b :=
  (reverse (n := 0) (m := 0) k).applyTo (hat_diag b) t

theorem up_map (t : small k b) : (up t).map = (restrict (cut k) X).comp t.map :=
  (forward (n := 0) (m := 0) k).apply_map rfl t

theorem down_map (t : big k b) : (down t).map = (restrict (diagonal k) X).comp t.map :=
  (reverse (n := 0) (m := 0) k).apply_map (hat_diag b) t

theorem retract (t : small k b) : down (up t) = t := by
  apply Sec.ext
  rw [down_map, up_map]
  apply Hom.ext
  intro i j x
  apply Hom.ext
  intro u v y
  exact congrArg (t.map.app x).app (Prod.ext rfl (Hom.at (cut_diagonal k) y.2))

theorem forward_read (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A))
    (t : small k b) : (forwardChecked c d).program.applyTo rfl t = up t := rfl

theorem reverse_read (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A))
    (t : big k b) : (reverseChecked c d).program.applyTo (hat_diag b) t = down t := rfl

/-- Obtain both the internal equation from system C and its validity
on arbitrary generalized elements. The semantic equation is proved
by computing the programs. -/
theorem equation (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) (t : small k b) :
    Nonempty (TmEq B Γ (.compose (.lam (Split.pull k (.var 0)))
        (.lam (sectionMap k (.var 0)))) .identity ((smallFill k A h).arrow (smallFill k A h))) ∧
    (reverseChecked c d).program.applyTo (hat_diag b)
      ((forwardChecked c d).program.applyTo rfl t) = t :=
  ⟨⟨(Split.retract c d).equation⟩, retract t⟩

def bigPull (t : big k b) (e : Hom V W) : big k (b.comp e) :=
  asFill ⟨t.map.comp e,
    (congrArg (fun z => Hom.comp z e) (asLift t).lies).trans (hat_pull b e).symm⟩

theorem up_natural (t : small k b) (e : Hom V W) :
    up (Diagrams.pull t e) = bigPull (up t) e :=
  Sec.ext (pre_natural (fullPlan k) _ _)

theorem down_natural (t : big k b) (e : Hom V W) :
    down (bigPull t e) = Diagrams.pull (down t) e :=
  Sec.ext (pre_natural (backPlan k) _ _)

theorem up_beta (t : small k b) (z : Hom W (geo Split.box)) :
    (Extension.eval (up t) z).map = action (fullPlan k) ((fresh _).comp z) t.map :=
  (forward (n := 0) (m := 0) k).eval rfl t z

theorem up_boundary (t : small k b) (z : Hom W (geo k.domain)) :
    (Extension.eval (up t) ((embed k.inc).comp z)).map =
      action (rimPlan k) ((fresh _).comp z) b := by
  rw [Extension.eval_boundary]
  exact pre_beta _ _ _

theorem down_beta (t : big k b) (z : Hom W (geo (simplex 3))) :
    (Extension.eval (down t) z).map = (Extension.eval t ((diagonal k).comp z)).map := by
  change (uncurry (down t).map).comp _ = _
  rw [down_map]
  rfl

end RSTT.Simplicial.Families.Sound
