import OpenReedy.Reader

/-!
# Simultaneous substitutions in the untagged coordinates

Matching of variables is given after tags have been forgotten. Factor
the tuple of actual readings first. Jointness in the tagged telescope
then identifies the factor with the supplied map by testing variables
whose input fibers agree. Global injectivity of forgetting is unnecessary.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Classifying Descent Descent.Coordinates
namespace Model
variable {L : Profile} (M : Model.{u} L) {Γ Δ : Context (language L)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem move (f : Classifying.Arrow Δ Γ) {u} (p : M.coords.Matches f u) :
    Reindexes (@M.table) (M.env Γ) (M.env Δ) f.map.points f.map.terms u := by
  obtain ⟨g,q,b⟩ := (M.built Γ).tuple (e' := M.env Δ) (forgetBase f.ok.base) f.map.terms
    (fun j => M.termAt (entry f j))
    (fun j => M.valueRead (entry f j))
    (fun j => by rw [M.valueType]; exact M.typeName (entry f j).code)
    (fun j => contents (f.typing j).regular.out)
  have h : Goes (M.env Γ) (M.env Δ) f.map.points u :=
    ⟨forgetBase f.ok.base,congrArg (fun a =>
      (snd terminal (Families.points (stage Γ.base))).comp a) p.points⟩
  have eq : u = g := by
    apply (M.built Γ).joint (h.unique q)
    intro i ty
    refine Tagged.Elem.ext (congrArg Tagged.Ty.tag ty) ?_
    rw [b]
    have c := p.vars i
    change (M.termAt (slot Γ i)).forget.pull u = (M.termAt (entry f i)).forget at c
    rw [M.slot_eq] at c
    exact c
  refine ⟨h,?_⟩
  intro i
  rw [eq,b]
  exact M.valueRead (entry f i)

theorem subTy (f : Classifying.Arrow Δ Γ) {u} (p : M.coords.Matches f u) (A : Code Γ) :
    (M.typeAt A).pull u = M.typeAt (A.pull f) :=
  ((M.typeName A).action (M.move f p)).agree (M.typeName (A.pull f)) Δ.wf.wf (A.pull f).ok

theorem subTm (f : Classifying.Arrow Δ Γ) {u} (p : M.coords.Matches f u)
    (a : Classifying.Value Γ) : (M.termAt a).pull u = M.termAt (a.pull f) := by
  refine ((M.valueRead a).subst (M.move f p)).agree (M.valueRead (a.pull f)) Δ.wf.wf ?_ (a.pull f).ok
  rw [Tagged.Elem.type_pull, M.valueType, M.valueType, M.subTy f p]
  exact M.tyRaw rfl

theorem basic : M.coords.Basic where
  nil _ _ _ u := ⟨u,rfl,fun _ e => e⟩
  head _ := rfl
  older A i := congrArg Tagged.Elem.forget (M.older A i)
  pair A _ u x h := by
    let C := (M.typeAt A).forget
    refine ⟨Split.model.pair C u x h,Split.model.p_pair C u x h,?_,?_⟩
    · change Element.pull (M.termAt A.last).forget _ = _
      erw [M.newest]
      exact Split.model.q_pair C u x h
    · intro z a b
      apply Split.model.hom_ext C
      · exact a.trans (Split.model.p_pair C u x h).symm
      · change Element.pull (M.termAt A.last).forget z = _ at b
        erw [M.newest] at b
        exact b.trans (Split.model.q_pair C u x h).symm
  typed a := congrArg Tagged.Ty.forget (M.valueType a)
  tyRaw := by
    intro _ A C p
    exact congrArg Tagged.Ty.forget (M.tyRaw (A := A) (C := C) p)
  tmRaw := by
    intro _ a b p q
    exact congrArg Tagged.Elem.forget (M.termCompare (a := a) (b := b) p q)
  subTy f _ p A := congrArg Tagged.Ty.forget (M.subTy f p A)
  subTm f _ p a := congrArg Tagged.Elem.forget (M.subTm f p a)

end Model
end
end RSTT.Simplicial.Split.Open
