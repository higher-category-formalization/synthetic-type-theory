import ModalFin.Context

/-!
# Horizontal vertices and the codiscrete object

The two inverse transposes act on substitutions. Only the horizontal
degree is changed. In particular, the action on vertical families is
retained during transposition.
-/
namespace ModalFin.Ctx
open Stage
universe u v w

variable {X : Ctx.{u}} {Y : Ctx.{v}} {Z : Ctx.{w}}

abbrev flat (X : Ctx.{u}) : Ctx.{u} where
  cell i := X.cell i.zero
  res a := X.res a.zero
  id_res _ := X.id_res _
  comp_res _ _ _ := X.comp_res _ _ _

def Sub.flatMap (f : Sub X Y) : Sub X.flat Y.flat where
  app i := f.app i.zero
  natural a x := f.natural a.zero x

abbrev sharp (X : Ctx.{u}) : Ctx.{u} where
  cell i := V i.h → X.cell i.zero
  res a p r := X.res a.zero (p (a.h.atV r))
  id_res _ := funext fun _ => X.id_res _
  comp_res _ _ _ := funext fun _ => X.comp_res _ _ _

def Sub.sharpMap (f : Sub X Y) : Sub X.sharp Y.sharp where
  app i p r := f.app i.zero (p r)
  natural a _ := funext fun _ => f.natural a.zero _

def eps (X : Ctx.{u}) : Sub X.flat X where
  app i p := X.res (erase i) p
  natural a p := by
    change _ = X.res _ (X.res a.zero p)
    rw [X.comp_res, X.comp_res]; rfl

theorem eps_natural (f : Sub X Y) :
    (X.eps.thenSub f) = f.flatMap.thenSub Y.eps :=
  Sub.ext fun _ x => (f.natural _ x).symm

def eta (X : Ctx.{u}) : Sub X X.sharp where
  app i p r := X.res (vertex i r) p
  natural {i j} a x := by
    funext r
    change X.res a.zero (X.res _ x) = X.res _ (X.res _ x)
    rw [X.comp_res, X.comp_res]; rfl

theorem eta_natural (f : Sub X Y) :
    (X.eta.thenSub f.sharpMap) = f.thenSub Y.eta :=
  Sub.ext fun _ x => funext fun _ => (f.natural _ x).symm

/-- A term defined under the sharp lock gives a family of vertices. -/
def close (f : Sub X.flat Y) : Sub X Y.sharp where
  app i x r := f.app i.zero (X.res (vertex i r) x)
  natural {i j} a x := by
    funext r
    change Y.res a.zero (f.app _ (X.res _ x)) = f.app i.zero (X.res _ (X.res _ x))
    rw [f.natural]
    change f.app _ (X.res _ (X.res _ x)) = _
    rw [X.comp_res, X.comp_res]; rfl

def openAt (f : Sub X Y.sharp) : Sub X.flat Y where
  app i x := Y.res (erase i) (f.app i.zero x 0)
  natural {i j} a x := by
    rw [Y.comp_res]
    change _ = Y.res (erase i) (f.app i.zero (X.res a.zero x) 0)
    rw [← f.natural]
    change _ = Y.res _ (Y.res _ (f.app j.zero x 0))
    rw [Y.comp_res]; rfl

theorem beta (f : Sub X.flat Y) : openAt (close f) = f := by
  apply Sub.ext; intro i x
  change Y.res (erase i) (f.app i.zero (X.res (vertex i.zero 0) x)) = _
  rw [at_zero, X.id_res, f.natural]
  change f.app _ (X.res (ident i.zero) x) = _
  rw [X.id_res]

theorem expand (f : Sub X Y.sharp) : close (openAt f) = f := by
  apply Sub.ext; intro i x; funext r
  change Y.res (erase i.zero) (f.app _ (X.res (vertex i r) x) 0) = _
  rw [← f.natural]
  change Y.res (vertex i.zero 0) (Y.res (ident i.zero) (f.app i x r)) = _
  rw [at_zero, Y.id_res, Y.id_res]

def flatSharp (X : Ctx.{u}) (Y : Ctx.{v}) :
    Iso (Sub X.flat Y) (Sub X Y.sharp) := ⟨close, openAt, beta, expand⟩

theorem close_pull (f : Sub X Y) (g : Sub Y.flat Z) :
    close (f.flatMap.thenSub g) = f.thenSub (close g) := by
  apply Sub.ext; intro i x; funext r
  exact congrArg (g.app i.zero) (f.natural (vertex i r) x).symm

theorem close_post (f : Sub X.flat Y) (g : Sub Y Z) :
    close (f.thenSub g) = (close f).thenSub g.sharpMap := rfl

theorem open_pull (f : Sub X Y) (g : Sub Y Z.sharp) :
    openAt (f.thenSub g) = f.flatMap.thenSub (openAt g) := rfl

theorem open_post (f : Sub X Y.sharp) (g : Sub Y Z) :
    openAt (f.thenSub g.sharpMap) = (openAt f).thenSub g :=
  Sub.ext fun _ _ => g.natural _ _

end ModalFin.Ctx
