import ReedyModal.Outer
import ReedyModal.Products
import ReedyModal.Parametricity

/-!
Relative soundness for a typed fragment with semantic type parameters.
We use the contextual eliminator (the scrutinee is the newest variable).
Substitution of any argument is available as a separate rule. The same
operation interprets both outer annotations.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
open OpenCodes.Geometry
namespace Rules
open Lock

abbrev Ty (X : Double.{u}) := Family Fib X

def correction (d : Display Fib.{u}) : Replacement (flatMap d.p) :=
  Classical.choice (existsReplacement _)

def box (A : Ty (Q X)) : Ty X :=
  let R := correction A.d
  ⟨⟨_,_,R.drop,R.fib⟩,ascend A.name⟩

theorem box_pull (A : Ty (Q X)) (g : Hom Y X) :
    box (A.pull (action g)) = (box A).pull g :=
  congrArg (Family.mk (box A).d) (ascend_pull A.name g)


def domain (A : Ty (Q X)) := Sec.context (flatMap A.d.p) (ascend A.name)

/-- The newest annotated variable becomes a value after locking. -/
def newest (A : Ty (Q X)) :
    Sec A.d.p (A.name.comp (action (Sec.drop (flatMap A.d.p) (ascend A.name)))) :=
  let s := Sec.var (flatMap A.d.p) (ascend A.name)
  ⟨descend s.map, (descend_post _ _).symm.trans ((congrArg descend s.lies).trans
    ((descend_pull _ _).trans (congrArg (fun t => Hom.comp t (action (Sec.drop _ _))) (Lock.beta _))))⟩

/-- Data for an outer annotation, indexed over the *unresolved* context
extension. Both source and target may merely be objectwise fibrations. -/
structure RuleData (p : Hom E B) extends Introduction p where
  source : Objectwise p
  target : Objectwise drop

def plain (d : Display Fib.{u}) : RuleData (flatMap d.p) :=
  ⟨(correction d).toIntroduction,flat_fib d.ok,componentwise (correction d).fib⟩

def locked (d : Display Fib.{u}) : RuleData (flatMap d.p) :=
  ⟨(correction d).toIntroduction.outer,flat_fib d.ok,flat_fib (correction d).fib⟩

variable {V : Double.{u}} {m : Hom Y V}

def choose (D : RuleData p) (d : Display Fib.{u}) : D.toIntroduction.Solution d.p :=
  Classical.choice (D.toIntroduction.solvable _ D.source D.target d.ok)

def branch (D : RuleData p) (a : Hom X B) (C : Ty (Sec.context D.drop a)) :
    Ty (Sec.context p a) := C.pull (D.toIntroduction.introAt a)

/-- Free terms relative to the split model's families, substitutions and
specified generators. This is a typed algebraic presentation. -/
inductive Derivation : {Γ : Double.{u}} → Ty Γ → Type (u+1) where
| param {Γ : Double.{u}} {A : Ty Γ} : A.Value → (Derivation A)
| reindex : ∀ {Γ W : Double.{u}} {A : Ty Γ} (g : Hom W Γ), Derivation A → Derivation (A.pull g)
| intro {Γ : Double.{u}} {A : Ty (Q Γ)} : Derivation A → Derivation (box A)
| elim {Γ : Double.{u}} (d : Display Fib.{u})
      (a : Hom Γ (flat d.V)) (C : Ty (Sec.context (plain d).drop a)) :
      Derivation (branch (plain d) a C) → Derivation C
| elimFlat {Γ : Double.{u}} (d : Display Fib.{u})
      (a : Hom Γ (flat d.V)) (C : Ty (Sec.context (locked d).drop a)) :
      Derivation (branch (locked d) a C) → Derivation C

def sound {Γ : Double.{u}} {A : Ty Γ} : Derivation A → A.Value
| .param x => x
| .reindex g t => (sound t).pull g
| @Derivation.intro _ T t => Lock.intro (correction T.d) (sound t)
| .elim d a C t =>
    Introduction.eliminate (choose (plain d) C.d) (a := a) (b := C.name) (sound t)
| .elimFlat d a C t =>
    Introduction.eliminate (choose (locked d) C.d) (a := a) (b := C.name) (sound t)

theorem value {A : Ty X} (t : Derivation A) : Nonempty A.Value := ⟨sound t⟩

theorem intro_sub {A : Ty (Q X)} (t : Derivation A) (g : Hom Y X) :
    (sound (.intro (.reindex (action g) t))).map = (sound (.reindex g (.intro t))).map :=
  Lock.intro_pull (correction A.d) (sound t) g

theorem beta (d : Display Fib.{u}) (a : Hom X (flat d.V))
    (C : Ty (Sec.context (plain d).drop a)) (t : Derivation (branch (plain d) a C)) :
    (sound (.elim d a C t)).pull ((plain d).toIntroduction.introAt a) = sound t :=
  Introduction.beta (choose (plain d) C.d) (a := a) (b := C.name) (sound t)

theorem beta_flat (d : Display Fib.{u}) (a : Hom X (flat d.V))
    (C : Ty (Sec.context (locked d).drop a)) (t : Derivation (branch (locked d) a C)) :
    (sound (.elimFlat d a C t)).pull ((locked d).toIntroduction.introAt a) = sound t :=
  Introduction.beta (choose (locked d) C.d) (a := a) (b := C.name) (sound t)

theorem sub_elim (d : Display Fib.{u}) (a : Hom X (flat d.V))
    (C : Ty (Sec.context (plain d).drop a)) (t : Derivation (branch (plain d) a C)) (g : Hom Y X) :
    sound (.elim d (a.comp g) (C.pull (lift (plain d).drop a g))
      (.reindex (lift (flatMap d.p) a g) t)) =
    sound (.reindex (lift (plain d).drop a g) (.elim d a C t)) :=
  Introduction.natural (choose (plain d) C.d) (a := a) (b := C.name) (sound t) g

theorem sub_elim_flat (d : Display Fib.{u}) (a : Hom X (flat d.V))
    (C : Ty (Sec.context (locked d).drop a)) (t : Derivation (branch (locked d) a C)) (g : Hom Y X) :
    sound (.elimFlat d (a.comp g) (C.pull (lift (locked d).drop a g))
      (.reindex (lift (flatMap d.p) a g) t)) =
    sound (.reindex (lift (locked d).drop a g) (.elimFlat d a C t)) :=
  Introduction.natural (choose (locked d) C.d) (a := a) (b := C.name) (sound t) g

end Rules
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
