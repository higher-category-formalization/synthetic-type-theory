import OpenReedy.Append

/-!
# One independent choice for each declaration

Fix a valid prefix and the typing of one more parameter telescope.
Assignments to the longer list split as an assignment to the prefix and
one family over its interpretation of the new telescope. This is a
statement about concrete split assignments, prior to any localization.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {R : Arity sig}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure Choices (L : Profile) where
  table : Table.{u} L
  ok : Admissible (@table)

namespace Choices

theorem ext {a b : Choices.{u} L} (e : @a.table = @b.table) : a = b := by
  cases a
  cases b
  cases e
  rfl

variable (v : (language L).Valid) (w : WFContext (arityBase (language L) R) R.tel)

def read (t : Choices.{u} L) : Model.{u} L := ⟨v,@t.table,t.ok⟩

def prefixOf (t : Choices.{u} (L ++ [R])) : Choices.{u} L :=
  ⟨Table.init (@t.table),Admissible.prefix t.ok v⟩

def add (a : Choices.{u} L) (V : TypeOver ((a.read v).space (domain w))) :
    Choices.{u} (L ++ [R]) :=
  let M := (a.read v).extend w V
  ⟨@M.table,M.ok⟩

theorem prefix_add (a : Choices.{u} L) (V : TypeOver ((a.read v).space (domain w))) :
    prefixOf v (add v w a V) = a :=
  ext (Table.init_snoc (@a.table) (((a.read v).built (domain w)).entry (R := R) V))

private theorem expose {t : Table.{u} L} {X : Double.{u}}
    {e : Env (arityBase theory.bare R) R.m X} (p : Built (@t) (arityBase theory.bare R) R.tel e)
    (x : Entry.{u} R) (q : X = x.space) (r : HEq e x.args) :
    ∃ V : TypeOver X, x = p.entry V := by
  cases x with
  | mk Y f h V =>
    change X = Y at q
    subst Y
    obtain rfl := eq_of_heq r
    exact ⟨_,rfl⟩

theorem decomposes (b : Choices.{u} (L ++ [R])) :
    ∃ V, add v w (prefixOf v b) V = b := by
  have p := ((prefixOf v b).read v).built (domain w)
  have h : Table.Extends (Table.init (@b.table)) (@b.table) := Table.init_extends (@b.table)
  obtain ⟨q,r⟩ := Built.compatible p (b.ok (Table.last L R)) (@h) w.wf w
  obtain ⟨V,e⟩ := expose (R := R) p (b.table (Table.last L R)) q r
  refine ⟨V,ext ?_⟩
  funext i Q a
  change Table.snoc (Table.init (@b.table)) (p.entry (R := R) V) a = b.table a
  by_cases k : i < L.length
  · exact Table.snoc_keep (Table.init (@b.table)) (p.entry (R := R) V) (Table.old k a)
  · obtain ⟨rfl,rfl⟩ := Table.newest k a
    rw [Table.snoc_last]
    exact e.symm

def split :
    (Σ a : Choices.{u} L, TypeOver ((a.read v).space (domain w))) ≃ Choices.{u} (L ++ [R]) :=
  _root_.Equiv.ofBijective (fun z => add v w z.1 z.2) (by
    constructor
    · rintro ⟨a,V⟩ ⟨b,W⟩ e
      change add v w a V = add v w b W at e
      have eq := congrArg (prefixOf v) e
      rw [prefix_add,prefix_add] at eq
      subst b
      have k := congrArg (fun z => z.table (Table.last L R)) e
      change ((a.read v).extend w V).table (Table.last L R) = ((a.read v).extend w W).table (Table.last L R) at k
      rw [Model.last,Model.last] at k
      obtain rfl := eq_of_heq (Entry.mk.inj k).2.2
      rfl
    · intro b
      obtain ⟨V,e⟩ := decomposes v w b
      exact ⟨⟨prefixOf v b,V⟩,e⟩)

end Choices
end
end RSTT.Simplicial.Split.Open
