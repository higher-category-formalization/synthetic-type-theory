import SectionTransfer.OrdinaryRezk
import SectionTransfer.ShapeRezk
import YonedaTransfer.Meaning

/-! Weak equivalences of the maps on total spaces, compatible with parameter restrictions. -/
namespace RSTT.Simplicial.Split.External.Real
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m l : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

open Meaning
variable {W V : Double.{u}} {e : Open.Env (stage B) m W} {T Y : FamilyAt W}

/-- The evaluating section for the term and its actual map of total spaces.
A single choice works after arbitrary parameter restriction. -/
def Stable (M : Open.Model.{u} L) {B : Base (language L) n}
    (e : Open.Env (stage B) m W) (a : Tm sig n m) (T Y : FamilyAt W) : Prop :=
  ∃ s : (arr T Y).Value, Eval (@M.table) e a ((arr T Y).elem s) ∧
    Levelwise (Fibers.total (body T Y s)) ∧
      ∀ {V : Double.{u}} (k : Hom V W), ∃ t : (arr (T.pull k) (Y.pull k)).Value,
        Eval (@M.table) (e.pull k) a ((arr (T.pull k) (Y.pull k)).elem t) ∧
        Levelwise (Fibers.total (body (T.pull k) (Y.pull k) t)) ∧
        (Fibers.total (body T Y s)).comp (Split.lift T.d.p T.name k) =
          (Split.lift Y.d.p Y.name k).comp
            (Fibers.total (body (T.pull k) (Y.pull k) t))

theorem stable (l : Legal (@M.table) Γ e) (u : HasType B Γ a (A.arrow D))
    (d : IsType B Γ D) (p : Named (@M.table) e A T) (q : Named (@M.table) e D Y)
    (v : Real M B Γ (A.isEquiv D a)) : Stable M e a T Y := by
  have h := d.regular.ctx.wf
  obtain ⟨s,i⟩ := Reads.atName ((M.result u).2 l) h u.regular.out (.pi p (q.shift h T))
  refine ⟨s,i,Meaning.weak l u d p q i v,?_⟩
  intro V k
  let t : (arr (T.pull k) (Y.pull k)).Value := Naturality.piPull T (Y.pull T.projection) s k
  have j : Eval (@M.table) (e.pull k) a ((arr (T.pull k) (Y.pull k)).elem t) :=
    eval_pull (M := M) h i k
  refine ⟨t,j,Meaning.weak (input_pull (M := M) h l k) u d (name_pull (M := M) h p k)
    (name_pull (M := M) h q k) j v,?_⟩
  have r := Naturality.applyAt_pull T (Y.pull T.projection) s k
  apply Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext rfl (Hom.at (congrArg Sec.map r) z))

theorem pointwise (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (r : Edge B Γ (A.arrow D) f g a) (l : Legal (@M.table) Γ e)
    (p : Named (@M.table) e (bi (A.arrow D) c f g a) T)
    (q : Named (@M.table) e (pointBi A D d f g a) Y) :
    Stable M e (evaluation C U r).term T Y :=
  stable l (evaluation C U r).typed (pointForm U r) p q (theorem103 C U r)

theorem isoExt (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
    (l : Legal (@M.table) Γ e) (p : Named (@M.table) e (isos (A.arrow D) c f g) T)
    (q : Named (@M.table) e (pointIso A D d f g) Y) :
    Stable M e (giveIso C U F G).1.term T Y :=
  stable l (giveIso C U F G).1.typed (pointIsoForm U F G) p q (theorem104 C U F G)

namespace Shapes
open Internal.Shapes

theorem pointwise (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (r : Edge B Γ (.diagram K D) f g a) (l : Legal (@M.table) Γ e)
    (p : Named (@M.table) e (bi (.diagram K D) c f g a) T)
    (q : Named (@M.table) e (pointBi K D d f g a) Y) :
    Stable M e (evaluation C U r).term T Y :=
  stable l (evaluation C U r).typed (pointForm U r) p q (theorem103 C U r)

theorem isoExt (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
    (l : Legal (@M.table) Γ e) (p : Named (@M.table) e (isos (.diagram K D) c f g) T)
    (q : Named (@M.table) e (pointIso K D d f g) Y) :
    Stable M e (giveIso C U F G).1.term T Y :=
  stable l (giveIso C U F G).1.typed (pointIsoForm U F G) p q (theorem104 C U F G)

end Shapes

end
end RSTT.Simplicial.Split.External.Real
