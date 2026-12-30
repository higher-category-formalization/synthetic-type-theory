import ModalUniverses.ReadLine
import ModalUniverses.Detection

/-! Directed univalence and the two implications of Axiom 6 as
propositions over a typed context. The predicates use the actual
split identity displays and are available as premises to proofs. -/
namespace RSTT.ModalSTT.Directed
open Universe Derives
variable {th : ModalTheory} {g : Raw} {D : Scope th g}

structure Locked (D : Scope th g) where
  ty : Raw
  typed : Derives th (.t (.lock g) ty)

theorem Locked.counit (T : Locked D) :
    Derives th (.m (.ext g (.box g T.ty)) (.target g T.ty) (.extract g T.ty)) :=
  .extract D.c T.typed

inductive Formula (D : Scope th g) where
| directed (a b : Code D)
| discrete (T : Locked D)
| null (T : Locked D)
| implies (A B : Formula D)

inductive Shows (H : Formula D → Prop) : Formula D → Prop where
| hyp {A} : H A → Shows H A
| univalence (a b) : Shows H (.directed a b)
| detect (T) : Shows H (.implies (.discrete T) (.null T))
| recover (T) : Shows H (.implies (.null T) (.discrete T))
| mp {A B} : Shows H (.implies A B) → Shows H A → Shows H B

/-- A test of the interval binder with both endpoint equations derived. -/
def Line.constant (a : Code D) : Line a a := by
  have t := codes D.c D.i
  have p := drop D.c t
  have u := compose D.cylinder D.c D.b p a.typed
  have e (i : Fin 2) : Derives th (.eq (.compose g (cyl g) base (Directed.face g i)
      (.compose (cyl g) g base (.drop g (.codes g I)) a.sub)) a.sub) := by
    have x := term D.c .empty (.terminal D.c) D.i (D.ends i)
    have v := congr .compose [g,cyl g,g] [.drop g (.codes g I)] (graphPair D.c t x)
    have w := v.trans (dropPair D.c D.c (.id D.c) t
      (convM x (.refl _) (pullId D.c t).symm (.refl _)))
    exact (assoc D.c D.cylinder (D.pin i) D.c p D.b a.typed).symm.trans
      ((congr .compose [g,g,base] [a.sub] w).trans (rightId D.c D.b a.typed))
  exact .bind _ u (e 0) (e 1)

end RSTT.ModalSTT.Directed

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Reading
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}} {G : World.{u+1}}
    {D : Scope th g} (r : Reading ρ D G)

include r in
theorem family_eval {h d : Raw} {K : World.{u+1}}
    (t : Derives th (.t h d)) (e : eval ρ h = .c K) :
    ∃ A : Fam K, eval ρ d = .t K A := by
  have q := sound r.model t
  simp only [Fact.map,e] at q
  generalize eval ρ d = v at q ⊢
  cases q
  exact ⟨_,rfl⟩

include r in
theorem lock_eval : eval ρ (.lock g) = .c G.lock := by
  change run .lock [eval ρ g] = _
  rw [r.context,run_lock]

def family (T : Locked D) : Fam G.lock := (r.family_eval T.typed r.lock_eval).choose

theorem counit (T : Locked D) : eval ρ (Raw.extract g T.ty) =
    .m (G.extend (G.boxTy (r.family T))) (G.motive (r.family T)) (G.counit (r.family T)) :=
  eval_extract G _ r.context (r.family_eval T.typed r.lock_eval).choose_spec

def meaning : Formula D → Fam G
| .directed a b => CodesModel.directed.pull (pair (r.name a) (r.name b))
| .discrete T => AtPoint.criterion (G:=G) (r.family T)
| .null T => Detection.iNull ((r.family T).pull G.unit)
| .implies A B => Detection.implication (meaning A) (meaning B)

theorem principles {H : Formula D → Prop} {P} (p : Shows H P)
    (h : ∀ A, H A → Nonempty (r.meaning A).Value) : Nonempty (r.meaning P).Value := by
  induction p with
  | hyp d => exact h _ d
  | univalence a b => exact r.directed a b
  | detect T => exact Detection.forward (G:=G) (r.family T)
  | recover T => exact Detection.backward (G:=G) (r.family T)
  | @mp A B _ _ f x =>
    obtain ⟨v⟩ := f
    obtain ⟨y⟩ := x
    let t := (r.meaning B).pull (r.meaning A).projection
    exact ⟨(applyAt t.name v).pull (Split.graph y)⟩

end Reading
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
