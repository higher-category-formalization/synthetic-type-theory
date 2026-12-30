import SimplicialSound.Change

/-!
# Acting on a single shape variable

The same syntax can be used on the big and on the boundary shapes.
A restriction between these two interpretations is judgmentally the
same at the underlying untyped value.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

variable {C : Shape I} {F : Shape J}

def fresh (K : Shape I) : Hom (geo K) (points (start.over K)) :=
  (enter start K).comp (pair (emptyPoint (geo K)) (.id _))
where
  emptyPoint (W : Double) : Hom W (points start) :=
    ⟨fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ h => nomatch h⟩,
     fun _ _ _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩

def argument (K : Shape I) :
    Holds (start.over K) (K.atPoint (.var 0)) := genericMember .nil K

abbrev Plan (K : Shape I) (L : Shape J) (d : Tree 1) := Chart (start.over K) L d

namespace Plan

variable {d : Tree 1}

def map (c : Plan K L d) : Hom (geo K) (geo L) := (Chart.map c).comp (fresh K)

/-- Reuse the same tree on the prescribed boundary of each shape. -/
theorem square (c : Plan K L d) (b : Plan C F d) (u : Shape.Inclusion theory C K)
    (v : Shape.Inclusion theory F L) :
    (map c).comp (embed u) = (embed v).comp (map b) :=
  Hom.ext fun _ => Subtype.ext rfl

def leaf (a : Point sig 1) (hs : Typed (start.over K).cube a J)
    (b : Holds (start.over K) (L.atPoint a)) : Plan K L (.leaf a) where
  wf := b.context
  fits := trivial
  typed _ h := by cases h; exact hs
  land y h := by cases h; exact b.proof.bind y.useAt
  agree _ h e := by cases h; cases e; exact .refl hs

end Plan

abbrev sixTree (k : Split.Side) := tree (n := 1) k (.var 0)
abbrev backTree (k : Split.Side) := Tree.leaf (diag (n := 1) k (.var 0))

def fullPlan (k : Split.Side) : Plan Split.box (simplex 3) (sixTree k) where
  wf := (argument Split.box).context
  fits := fit k (.var 0)
  typed y h := (result (argument Split.box).proof y h).typed
  land y h := inBox (argument Split.box).proof y h
  agree y h e := (result (argument Split.box).proof y h).agree (result (argument Split.box).proof y e)

def rimPlan (k : Split.Side) : Plan k.domain k.rim (sixTree k) := by
  let u := argument k.domain
  let b := k.inc.apply (.var 0) u.proof
  exact ⟨u.context,fit k (.var 0),
    fun y h => (result b y h).typed,
    fun y h => rim (.var 0) (result b y h) (inBox b y h) (u.proof.bind y.useAt),
    fun y h e => (result b y h).agree (result b y e)⟩

def backPlan (k : Split.Side) : Plan (simplex 3) Split.box (backTree k) :=
  Plan.leaf _ (diagTyped k (.var 0)) (diagMember k (.var 0) (argument (simplex 3)))

def rimBackPlan (k : Split.Side) : Plan k.rim k.domain (backTree k) :=
  Plan.leaf _ (diagTyped k (.var 0)) (diagRim (.var 0) (argument k.rim))

def cut (k : Split.Side) := Plan.map (fullPlan k)
def rimCut (k : Split.Side) := Plan.map (rimPlan k)
def diagonal (k : Split.Side) := Plan.map (backPlan k)
def rimDiagonal (k : Split.Side) := Plan.map (rimBackPlan k)

theorem cut_square (k : Split.Side) :
    (cut k).comp (embed k.inc) = (embed (hornInSimplex 3 k.index)).comp (rimCut k) :=
  Plan.square (fullPlan k) (rimPlan k) _ _

theorem diagonal_square (k : Split.Side) :
    (diagonal k).comp (embed (hornInSimplex 3 k.index)) = (embed k.inc).comp (rimDiagonal k) :=
  Plan.square (backPlan k) (rimBackPlan k) _ _

theorem tree_change (k : Split.Side) (p : Point sig n) (σ : PSub sig n m) :
    change σ (tree k p) = tree k (p.subst σ) := by
  cases k <;> simp only [tree,six,Split.small,large,change,PrismRetract.triple,Point.subst]

theorem diag_change (k : Split.Side) (p : Point sig n) (σ : PSub sig n m) :
    (diag k p).subst σ = diag k (p.subst σ) := by
  cases k <;> rfl

/-- The two-step computation at the fixed leaf uses the *actual*
Foundation diagonal and reachability derivation. -/
theorem cut_diagonal (k : Split.Side) :
    (cut k).comp (diagonal k) = .id _ := by
  apply Hom.ext
  intro i j x
  let z := (fresh (simplex 3)).app x
  let v := fixed (Ξ := (start.over (simplex 3)).cube) (Φ := (start.over (simplex 3)).faces)
    k (.var 0)
  have a := argument (simplex 3)
  have e := diagMember k (.var 0) a
  let b := e.proof
  let c : Chart (start.over (simplex 3)) (simplex 3) (tree k (diag k (.var 0))) :=
    ⟨a.context, fit k (diagTyped k (.var 0)),fun y f => (result b y f).typed,
      fun y f => inBox b y f, fun y f g => (result b y f).agree (result b y g)⟩
  let σ : PSub sig 1 1 := fun _ => diag k (.var 0)
  have d := value_change (sixTree k) σ z.val
  have m : change σ (sixTree k) = tree k (diag k (.var 0)) := tree_change k (.var 0) σ
  rw [m] at d
  have r := c.compute z (active_of_reach z.property.1 z.property.2 v.2.1)
  have t : (chain i).eval z.val v.1 = x.val :=
    (chain_models i).sound v.2.2 z.property.1 z.property.2
  apply Subtype.ext
  have E : ((fresh Split.box).app ((diagonal k).app x)).val = (chain i).pull z.val σ := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  change (chain i).eval ((fresh Split.box).app ((diagonal k).app x)).val
    (choose ((fresh Split.box).app ((diagonal k).app x)).val (sixTree k)) = x.val
  rw [E]
  exact d.symm.trans (r.trans t)

theorem cut_rim_diagonal (k : Split.Side) :
    (rimCut k).comp (rimDiagonal k) = .id _ := by
  apply mono (hornInSimplex 3 k.index)
  apply Hom.ext
  intro i j z
  exact Hom.at (cut_diagonal k) ((embed (hornInSimplex 3 k.index)).app z)

end RSTT.Simplicial.Families.Sound
