import ModalFin.Adjunction

/-!
# The left adjoint of horizontal flattening

Take the quotient of horizontal vertices by horizontal connectedness
at each fixed vertical stage. This construction concerns substitutions
of bare bisimplicial sets. Its output need not be a fibrant context.
-/
namespace ModalFin.Ctx
open Stage
universe u v w

namespace Components

inductive Connected (X : Ctx.{u}) (v : Nat) :
    X.cell ⟨0, v⟩ → X.cell ⟨0, v⟩ → Prop where
  | cell {h : Nat} (x : X.cell ⟨h, v⟩) (a b : V h) :
    Connected X v (X.res (vertex ⟨h, v⟩ a) x) (X.res (vertex ⟨h, v⟩ b) x)

def obj (X : Ctx.{u}) (i : Stage) := Quot (Connected X i.v)

variable {X : Ctx.{u}} {Y : Ctx.{v}} {i j k : Stage}

def classOf (i : Stage) (x : X.cell i.zero) : obj X i := Quot.mk _ x

def restrict (a : Arr i j) : obj X j → obj X i :=
  Quot.lift (fun x => classOf i (X.res a.zero x)) (by
    intro x y h
    cases h with
    | @cell n x r s =>
      let g : Arr ⟨n, i.v⟩ ⟨n, j.v⟩ := ⟨.id _, a.v⟩
      have p := Connected.cell (X.res g x) r s
      rw [X.comp_res, X.comp_res] at p
      rw [X.comp_res, X.comp_res]
      exact Quot.sound p)

theorem restrict_vertex (a : Arr i j) (x : X.cell j) (p : V i.h) (q : V j.h) :
    restrict a (classOf j (X.res (vertex j q) x)) = classOf i (X.res (vertex i p) (X.res a x)) := by
  have e : classOf j (X.res (vertex j q) x) = classOf j (X.res (vertex j (a.h.atV p)) x) :=
    Quot.sound (Connected.cell x q _)
  rw [e]
  change classOf i (X.res _ (X.res _ x)) = _
  rw [X.comp_res, X.comp_res]
  rfl

end Components

open Components

abbrev shape (X : Ctx.{u}) : Ctx.{u} where
  cell := obj X
  res := restrict
  id_res {i} x := by
    refine Quot.inductionOn x fun y => ?_
    change classOf i (X.res (ident i.zero) y) = classOf i y
    rw [X.id_res]
  comp_res {i j k} a b x := by
    refine Quot.inductionOn x fun y => ?_
    change classOf i (X.res a.zero (X.res b.zero y)) = _
    rw [X.comp_res]
    rfl

variable {X : Ctx.{u}} {Y : Ctx.{v}} {Z : Ctx.{w}}

def unit (X : Ctx.{u}) : Sub X X.shape where
  app i x := classOf i (X.res (vertex i 0) x)
  natural a x := restrict_vertex a x _ _

def Sub.shapeMap (f : Sub X Y) : Sub X.shape Y.shape where
  app i := Quot.lift (fun y => classOf i (f.app i.zero y)) (by
    intro x y h
    cases h with
    | cell x r s =>
      rw [← f.natural, ← f.natural]
      exact Quot.sound (Connected.cell _ _ _))
  natural {i j} a x := by
    refine Quot.inductionOn x fun y => ?_
    change classOf i (Y.res a.zero (f.app j.zero y)) = _
    rw [f.natural]
    rfl

theorem unit_natural (f : Sub X Y) :
    X.unit.thenSub f.shapeMap = f.thenSub Y.unit := by
  apply Sub.ext; intro i x
  change classOf i (f.app i.zero (X.res (vertex i 0) x)) = _
  rw [← f.natural]; rfl

theorem shapeMap_id (X : Ctx.{u}) : (identity X).shapeMap = identity X.shape := by
  apply Sub.ext; intro i x
  exact Quot.inductionOn x fun _ => rfl

theorem shapeMap_comp (f : Sub X Y) (g : Sub Y Z) :
    (f.thenSub g).shapeMap = f.shapeMap.thenSub g.shapeMap := by
  apply Sub.ext; intro i x
  exact Quot.inductionOn x fun _ => rfl

def descend (f : Sub X Y.flat) : Sub X.shape Y where
  app i := Quot.lift (fun y => Y.res (erase i) (f.app i.zero y)) (by
    intro x y h
    cases h with
    | cell x r s =>
      rw [← f.natural, ← f.natural]
      rfl)
  natural {i j} a x := by
    refine Quot.inductionOn x fun y => ?_
    change Y.res a (Y.res (erase j) (f.app j.zero y)) =
      Y.res _ (f.app i.zero (X.res a.zero y))
    rw [← f.natural]
    change _ = Y.res _ (Y.res _ _)
    rw [Y.comp_res, Y.comp_res]; rfl

def ascend (g : Sub X.shape Y) : Sub X Y.flat where
  app i x := g.app i.zero (classOf i.zero (X.res (vertex i 0) x))
  natural {i j} a x := by
    change Y.res a.zero _ = _
    rw [g.natural]
    exact congrArg (g.app i.zero) (restrict_vertex a x 0 0)

theorem descend_ascend (g : Sub X.shape Y) : descend (ascend g) = g := by
  apply Sub.ext; intro i x
  refine Quot.inductionOn x fun y => ?_
  change Y.res (erase i) (g.app i.zero (classOf i.zero (X.res (vertex i.zero 0) y))) = _
  rw [at_zero, X.id_res, g.natural]
  change g.app i (classOf i (X.res (ident i.zero) y)) = _
  rw [X.id_res]; rfl

theorem ascend_descend (f : Sub X Y.flat) : ascend (descend f) = f := by
  apply Sub.ext; intro i x
  change Y.res (vertex i.zero 0) (f.app i.zero (X.res (vertex i 0) x)) = _
  rw [← f.natural, at_zero, Y.id_res]
  exact Y.id_res _

theorem descend_pull (f : Sub X Y) (g : Sub Y Z.flat) :
    descend (f.thenSub g) = f.shapeMap.thenSub (descend g) := by
  apply Sub.ext; intro i x
  exact Quot.inductionOn x fun _ => rfl

theorem descend_post (f : Sub X Y.flat) (g : Sub Y Z) :
    descend (f.thenSub g.flatMap) = (descend f).thenSub g := by
  apply Sub.ext; intro i x
  exact Quot.inductionOn x fun _ => g.natural _ _

def shapeFlat (X : Ctx.{u}) (Y : Ctx.{v}) :
    Iso (Sub X.shape Y) (Sub X Y.flat) := ⟨ascend, descend, descend_ascend, ascend_descend⟩

end ModalFin.Ctx
