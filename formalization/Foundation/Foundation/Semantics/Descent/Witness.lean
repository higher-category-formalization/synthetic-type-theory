import Foundation.Semantics.Descent.Transport
import Foundation.Semantics.Descent.Change
/-!
# Choosing a restricted telescope before proving tree independence

Each component may be witnessed by any typing or formation tree for the
substituted expression. Requiring the canonical reindexed tree here
would constrain the evaluator before the comparison has been proved.
-/
namespace RSTT.Descent.Coordinates
open Ordinary Classifying Semantics
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {X Y : Context T} {D : Coordinates T M}

/-- A mixed tuple in which each component has some witnessing typing. -/
structure Inputs (D : Coordinates T M) (f : Arrow Y X) (u : M.Hom (D.obj Y) (D.obj X)) : Prop where
  points : M.comp (D.erase X) u = M.comp (D.base.act f.ok.base) (D.erase Y)
  vars : ∀ i, ∃ y : Value Y, y.expr = (entry f i).expr ∧ y.tp = (entry f i).tp ∧
    M.subTm (D.val (slot X i)) u = D.val y

theorem Matches.inputs {f : Arrow Y X} {u} (h : D.Matches f u) : D.Inputs f u :=
  ⟨h.points,fun i => ⟨_,rfl,rfl,h.vars i⟩⟩

structure Witness (D : Coordinates T M) : Prop where
  nil : ∀ {n} (B : Base T n) (w : WF B.cube B.faces) {W : M.Con}
    (u : M.Hom W (D.base.ob B)),
    ∃ f : M.Hom W (D.obj (nilContext B w)), M.comp (D.erase _) f = u ∧
      ∀ g, M.comp (D.erase _) g = u → g = f
  head : ∀ {Γ} (A : Code Γ), M.comp (D.erase Γ) (D.proj A) = D.erase A.snoc
  older : ∀ {Γ} (A : Code Γ) (i : Fin Γ.m),
    M.subTm (D.val (slot Γ i)) (D.proj A) = D.val (slot A.snoc i.succ)
  pair : ∀ {Γ} (A : Code Γ) {W : M.Con} (u : M.Hom W (D.obj Γ)) (a : M.Tm W),
    M.tp a = M.subTy (D.ty A) u →
    ∃ v : M.Hom W (D.obj A.snoc), M.comp (D.proj A) v = u ∧ M.subTm (D.val A.last) v = a ∧
      ∀ z, M.comp (D.proj A) z = u → M.subTm (D.val A.last) z = a → z = v
  last : ∀ {X} (A : Code X), M.tp (D.val A.last) = M.subTy (D.ty A) (D.proj A)
  typed : ∀ {X} (x : Value X), ∃ A : Code X, A.expr = x.tp ∧ M.tp (D.val x) = D.ty A
  types : ∀ {X Y} (f : Arrow Y X) {u}, D.Inputs f u → D.TracksTypes f u
  terms : ∀ {X Y} (f : Arrow Y X) {u}, D.Inputs f u → D.Tracks f u

namespace Witness
variable (W : D.Witness)
include W

theorem basic (I : D.TreeIndependent) : D.Basic where
  nil := W.nil
  head := W.head
  older := W.older
  pair := W.pair
  typed x := by
    obtain ⟨_,p,t⟩ := W.typed x
    exact t.trans (I.tyRaw p)
  tyRaw := I.tyRaw
  tmRaw := I.tmRaw
  subTy f _ h := I.pullType (W.types f h.inputs)
  subTm f _ h := I.pull (W.terms f h.inputs)

/-- Extend either of two independently chosen telescope presentations. -/
theorem lift (A : Code X) (C : Code Y) (g : M.Hom (D.obj Y) (D.obj X))
    (t : D.ty C = M.subTy (D.ty A) g) :
    ∃ k, M.Cartesian g (D.proj A) (D.proj C) k ∧ M.subTm (D.val A.last) k = D.val C.last := by
  obtain ⟨k,h,b,_⟩ := W.pair A (M.comp g (D.proj C)) (D.val C.last)
    (by rw [W.last,t,M.subTy_comp])
  refine ⟨k,⟨h,?_⟩,b⟩
  intro Z u v e
  let x := M.subTm (D.val A.last) v
  obtain ⟨j,p,q,d⟩ := W.pair C u x (by
    unfold x; rw [M.tp_subTm,W.last,t,M.subTy_comp,M.subTy_comp,e])
  refine ⟨j,p,?_,?_⟩
  · obtain ⟨_,_,_,uniq⟩ := W.pair A (M.comp (D.proj A) v) x
      (by unfold x; rw [M.tp_subTm,W.last,M.subTy_comp])
    exact (uniq _ (by rw [← M.assoc,h,M.assoc,p,e]) (by rw [← M.subTm_comp,b,q])).trans
      (uniq _ rfl rfl).symm
  · intro l hl eq
    apply d _ hl
    rw [← b,M.subTm_comp,eq]

variable {n m : Nat} {B U : Base T n} {Γ : Ctx S n m}

omit W in
theorem tuple {w : WFContext B Γ} {v : WFContext U Γ} {r : BaseMap B U Point.var}
    {g : M.Hom (D.obj (fiber v)) (D.obj (fiber w))}
    (p : M.comp (D.erase _) g = M.comp (D.base.act r) (D.erase _))
    (k : ∀ i : Fin m, M.subTm (D.val (slot (fiber w) i)) g = D.val (slot (fiber v) i)) :
    D.Inputs (faces w v r) g :=
  ⟨p,fun i => ⟨slot (fiber v) i,rfl,(Arrow.ty_id (Γ := fiber w) _).symm,k i⟩⟩

omit W in
theorem restrict (L : D.Witness) {m} {Γ : Ctx S n m} (r : BaseMap B U Point.var) (w : WFContext B Γ) :
    ∃ (v : WFContext U Γ) (g : M.Hom (D.obj (fiber v)) (D.obj (fiber w))),
      M.Cartesian (D.base.act r) (D.erase (fiber w)) (D.erase (fiber v)) g ∧
      ∀ i : Fin m, M.subTm (D.val (slot (fiber w) i)) g = D.val (slot (fiber v) i) :=
    match w with
    | .nil s => by
      let v : WFContext U .nil := .nil r.wf
      obtain ⟨g,h,_⟩ := L.nil B s (M.comp (D.base.act r) (D.erase (fiber v)))
      refine ⟨v,g,⟨h,?_⟩,fun i => Fin.elim0 i⟩
      intro Z a b e
      obtain ⟨j,p,k⟩ := L.nil U r.wf a
      refine ⟨j,p,?_,fun z l _ => k z l⟩
      obtain ⟨_,_,d⟩ := L.nil B s (M.comp (D.base.act r) a)
      exact (d _ (by erw [← M.assoc,h,M.assoc,p]; rfl)).trans (d _ e.symm).symm
    | .snoc x a => by
      obtain ⟨y,g,c,k⟩ := restrict L r x
      obtain ⟨⟨E,d⟩,h,t⟩ := L.types _ (tuple c.comm k) (family x a)
      have he : E = (family x a).expr := h.trans (Arrow.ty_id _)
      subst E
      obtain ⟨j,p,b⟩ := L.lift (family x a) (family y d) g t.symm
      have sq := c.paste p
      erw [L.head,L.head] at sq
      refine ⟨.snoc y d,j,sq,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact b
      | succ i =>
        change M.subTm (D.val (slot (family x a).snoc i.succ)) j =
          D.val (slot (family y d).snoc i.succ)
        erw [← L.older (family x a) i,← L.older (family y d) i,M.subTm_comp,p.comm,← M.subTm_comp,k]

end Witness
end RSTT.Descent.Coordinates
