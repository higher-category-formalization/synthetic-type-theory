import Diagrams.Split.Induction

/-! Recover the telescope with two independent binders of the curried
eliminator and contractibility predicate in Foundation. -/
namespace RSTT.Simplicial.Split.Paths
open Transfer Double Families
universe u
variable {E B X W V Y : Double.{u}} {p : Hom E B} (P : Paths p)

/-- The basepoint a and the variable endpoint. -/
def ends (a : Hom X E) : Hom (Sec.context p (p.comp a)) (diagonals p) :=
  Sec.extend (a.comp (Sec.drop _ _)) (Sec.var _ _)

abbrev doubleCtx (a : Hom X E) := Sec.context P.q (ends a)
abbrev based (a : Hom X E) := Sec.context P.source a

def combine (a : Hom X E) : Hom (P.doubleCtx a) (P.based a) :=
  Sec.extend ((Sec.drop _ _).comp (Sec.drop _ _)) ⟨(Sec.var _ _).map,by
    apply Hom.ext; intro k l z; exact congrArg Subtype.val z.property |> congrArg Prod.fst⟩

def separate (a : Hom X E) : Hom (P.based a) (P.doubleCtx a) := by
  let y : Hom (P.based a) (Sec.context p (p.comp a)) :=
    Sec.extend (Sec.drop _ _) ⟨P.target.comp (Sec.var _ _).map,by
      apply Hom.ext; intro m n z
      exact (P.q.app z.val.2).property.trans (congrArg p.app z.property)⟩
  exact Sec.extend y ⟨(Sec.var _ _).map, Hom.ext fun z =>
    Subtype.ext (Prod.ext z.property rfl)⟩

theorem combine_separate (a : Hom X E) :
    (P.combine a).comp (P.separate a) = .id _ := rfl

theorem separate_combine (a : Hom X E) :
    (P.separate a).comp (P.combine a) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl
    (congrArg (fun t => t.val.2) z.property))) rfl)

def rebase (a : Hom X E) (g : Hom W X) :
    Hom (P.doubleCtx (a.comp g)) (P.doubleCtx a) :=
  Sec.extend ((lift p (p.comp a) g).comp (Sec.drop _ _)) (Sec.var _ _)

theorem separate_natural (a : Hom X E) (g : Hom W X) :
    (P.rebase a g).comp (P.separate (a.comp g)) =
      (P.separate a).comp (lift P.source a g) := rfl

variable {P} {m : Hom Y V} {a : Hom X E} {C : Hom (P.doubleCtx a) V}

def origin (P : Paths p) (a : Hom X E) := (P.separate a).comp (P.reflAt a)

def induction (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) : Sec m C :=
  let e := eliminate j (b := C.comp (P.separate a)) d
  ⟨e.map.comp (P.combine a), (congrArg (fun f => Hom.comp f (P.combine a)) e.lies).trans
    (congrArg C.comp (P.separate_combine a))⟩

theorem induction_beta (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) :
    (induction j d).pull (P.origin a) = d :=
  beta j (b := C.comp (P.separate a)) d

theorem induction_pull (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) (g : Hom W X) :
    induction j (a := a.comp g) (C := C.comp (P.rebase a g)) (d.pull g) =
      (induction j d).pull (P.rebase a g) :=
  Sec.ext (congrArg (fun s => s.map.comp (P.combine (a.comp g)))
    (natural j (b := C.comp (P.separate a)) d g))

abbrev result (P : Paths p) (m : Hom Y V) (a : Hom X E)
    (C : Hom (P.doubleCtx a) V) :=
  Sec (function p (function P.q m)) (encode (p := p) (a := p.comp a) (encode C).map).map

def curried (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) : P.result m a C :=
  lam (lam (induction j d))

def twice (P : Paths p) (C : Hom (P.doubleCtx a) V) (s : P.result m a C) : Sec m C :=
  applyAt C (applyAt (encode C).map s)

theorem curried_beta (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) :
    (P.twice C (curried j d)).pull (P.origin a) = d := by
  unfold curried twice
  rw [piBeta,piBeta,induction_beta]

theorem curried_pull (j : P.Solution m) (d : Sec m (C.comp (P.origin a))) (g : Hom W X) :
    (curried j (a := a.comp g) (C := C.comp (P.rebase a g)) (d.pull g)).map =
      (curried j d).map.comp g := by
  unfold curried
  rw [induction_pull]
  have h := lam_natural (lam (induction j d)) g
  have e := lam_natural (induction j d) (lift p (p.comp a) g)
  exact Eq.trans (by
    apply Hom.ext; intro k l z
    apply Cell.ext
    · exact Hom.at (congrArg (fun f => (encode f).map)
        (name_pull C (lift p (p.comp a) g))) z
    · intro i j x y t h₁ h₂
      apply Subtype.ext
      exact Prod.ext rfl (Hom.at e _)) h

end RSTT.Simplicial.Split.Paths
