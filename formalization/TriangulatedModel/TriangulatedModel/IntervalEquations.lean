import TriangulatedModel.LatticeTerms

/-! # Interval equations and empty elimination in every context -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable {X Y : Cubes.{u}}

abbrev read (i : X ⟶ interval) (P : Shapeᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (X.obj P).obj d) : Interval.Value P.unop := (i.app P).app d x

variable (i j k : X ⟶ interval)

theorem botLe : meet (lo X) i = lo X := by
  ext P d x
  exact bot_inf_eq (read i P d x)

theorem leTop : meet i (hi X) = i := by
  ext P d x
  exact inf_top_eq (read i P d x)

theorem leSelf : meet i i = i := by
  ext P d x
  exact inf_idem (read i P d x)

theorem meetComm : meet i j = meet j i := by
  ext P d x
  exact inf_comm (read i P d x) (read j P d x)

theorem joinComm : join i j = join j i := by
  ext P d x
  exact sup_comm (read i P d x) (read j P d x)

theorem meetAssoc : meet (meet i j) k = meet i (meet j k) := by
  ext P d x
  exact inf_assoc (read i P d x) (read j P d x) (read k P d x)

theorem joinAssoc : join (join i j) k = join i (join j k) := by
  ext P d x
  exact sup_assoc (read i P d x) (read j P d x) (read k P d x)

theorem meetAbsorb : meet i (join i j) = i := by
  ext P d x
  exact (show read i P d x ⊓ (read i P d x ⊔ read j P d x) = _ from inf_sup_self)

theorem joinAbsorb : join i (meet i j) = i := by
  ext P d x
  exact (show read i P d x ⊔ (read i P d x ⊓ read j P d x) = _ from sup_inf_self)

theorem meetDistrib : meet i (join j k) = join (meet i j) (meet i k) := by
  ext P d x
  exact inf_sup_left (read i P d x) (read j P d x) (read k P d x)

def voidSet : Sets.{u} := (Functor.const _).obj PEmpty.{u+1}
def emptyDisplay : Display.{u} :=
  ⟨_,_,terminal.from (vertical.obj voidSet),vertical_fibrant voidSet⟩
def empty (X : Cubes.{u}) : Family X := ⟨emptyDisplay,terminal.from X⟩

theorem empty_small : emptyDisplay.{u+1}.Bounded := by
  intro j y
  exact small_of_injective (f := fun _ => ()) (fun a _ _ =>
    nomatch (show PEmpty.{u+2} from a.1))

theorem bottom_ne_top (h : lo X = hi X) (P : Shapeᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (X.obj P).obj d) : False :=
  Interval.distinct.{u} P.unop
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h P) d) x)

def absurdTerm (A : Family X)
    (h : ∀ P d, (X.obj P).obj d → False) : A.Value :=
  ⟨{ app := fun P => { app := fun d => ↾fun x => (h P d x).elim
                       naturality := by intro d e f; ext x; exact (h P d x).elim }
     naturality := by intro P Q f; ext d x; exact (h P d x).elim },
   by ext P d x; exact (h P d x).elim⟩

def apart (p : (Id (lo X) (hi X)).Value) : (empty X).Value :=
  absurdTerm _ (bottom_ne_top (equal _ _ p))

def emptyElim (e : (empty X).Value) (A : Family X) : A.Value :=
  absurdTerm _ fun P d x => nomatch (show PEmpty.{u+1} from (e.val.app P).app d x)

theorem empty_unique (e : (empty X).Value) {A : Family X} (a b : A.Value) : a = b := by
  apply Subtype.ext
  ext P d x
  nomatch (show PEmpty.{u+1} from (e.val.app P).app d x)

end A2
end RSTT.Triangulated.Context
