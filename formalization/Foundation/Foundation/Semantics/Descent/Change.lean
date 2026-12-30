import Foundation.Semantics.Descent.Soundness

/-! Restricting an entire ordinary context to stronger faces is cartesian
already at the level of Basic coordinates, before descent to conversion. -/
namespace RSTT.Descent.Coordinates.Basic
open Classifying Semantics Ordinary
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {D : Coordinates T M} (L : D.Basic) {n m : Nat} {B U : Base T n}
  {Γ : Ctx S n m} {A : Ty S n m}
include L

theorem proj_face (w : WFContext B Γ) (v : WFContext U Γ) (r : BaseMap B U Point.var)
    (a : IsType B Γ A) (b : IsType U Γ A) :
    M.comp (D.proj (family w a)) (L.eval (faces (.snoc w a) (.snoc v b) r)) =
      M.comp (L.eval (faces w v r)) (D.proj (family v b)) := by
  let f := faces (.snoc w a) (.snoc v b) r
  have h := ((L.split (family w a) f _).mp (L.computes f)).1
  apply Eq.trans (L.unique _ _ h).symm
  apply L.unique
  constructor
  · erw [← M.assoc,(L.computes _).points,M.assoc,L.head]
    exact congrArg (fun x => M.comp x _) (D.base.proof _ _)
  · intro i
    erw [← M.subTm_comp,(L.computes _).vars]
    have e : D.val (entry (faces w v r) i) = D.val (slot (fiber v) i) :=
      L.tmRaw rfl (Arrow.ty_id _)
    erw [e,L.older]
    exact L.tmRaw rfl ((older_type _ _ _).trans (Arrow.ty_id _)).symm

theorem last_face (w : WFContext B Γ) (v : WFContext U Γ) (r : BaseMap B U Point.var)
    (a : IsType B Γ A) (b : IsType U Γ A) :
    M.subTm (D.val (family w a).last) (L.eval (faces (.snoc w a) (.snoc v b) r)) =
      D.val (family v b).last :=
  L.facesEq _ _ r (.var (.snoc w a) 0) (.var (.snoc v b) 0)

theorem square (w : WFContext B Γ) (v : WFContext U Γ) (r : BaseMap B U Point.var)
    (a : IsType B Γ A) (b : IsType U Γ A) :
    M.Cartesian (L.eval (faces w v r)) (D.proj (family w a)) (D.proj (family v b))
      (L.eval (faces (.snoc w a) (.snoc v b) r)) := by
  have h := L.proj_face w v r a b
  have k := L.last_face w v r a b
  refine ⟨h,?_⟩
  intro W u z e
  have ty : D.ty (family v b) = M.subTy (D.ty (family w a)) (L.eval (faces w v r)) :=
    (L.tyRaw (Arrow.ty_id _).symm).trans (L.code _ _).symm
  have tp : M.tp (D.val (family w a).last) =
      M.subTy (D.ty (family w a)) (D.proj (family w a)) := by
    erw [← L.projection,L.code,L.typed]
    apply L.tyRaw
    change A.sub TSub.shift = (A.ps Point.var).sub TSub.shift
    erw [Ty.ps_id]
  let t := M.subTm (D.val (family w a).last) z
  obtain ⟨j,p,q,d⟩ := L.pair (family v b) u t (by
    unfold t; erw [M.tp_subTm,tp,ty,M.subTy_comp,M.subTy_comp,e])
  refine ⟨j,p,?_,?_⟩
  · obtain ⟨_,_,_,uniq⟩ := L.pair (family w a) (M.comp (D.proj (family w a)) z) t
      (by unfold t; erw [M.tp_subTm,tp,M.subTy_comp])
    exact (uniq _ (by erw [← M.assoc,h,M.assoc,p,e]) (by erw [← M.subTm_comp,k,q])).trans
      (uniq _ rfl rfl).symm
  · intro l hl eq
    apply d _ hl
    erw [← k,M.subTm_comp,eq]

private def frame (U : Base T n) : ∀ {m} (Γ : Ctx S n m), WFContext U Γ → Prop
  | _, .nil, z => ∃ t, z = Derivation.nil t
  | _, .snoc C A, z => ∃ (x : WFContext U C) (a : IsType U C A), z = Derivation.snoc x a

omit L in
private theorem view {Γ : Ctx S n m} (v : WFContext U Γ) : frame U Γ v := by
  cases v with
  | nil t => exact ⟨t,rfl⟩
  | snoc y b => exact ⟨y,b,rfl⟩

theorem faces_cartesian (w : WFContext B Γ) (v : WFContext U Γ)
    (r : BaseMap B U Point.var) :
    M.Cartesian (D.base.act r) (D.erase (fiber w)) (D.erase (fiber v))
      (L.eval (faces w v r)) := by
  let rec go {m} {Γ : Ctx S n m} (w : WFContext B Γ) :
      ∀ v : WFContext U Γ, M.Cartesian (D.base.act r) (D.erase (fiber w)) (D.erase (fiber v))
        (L.eval (faces w v r)) :=
    match w with
    | .nil s => by
      intro z; obtain ⟨t,rfl⟩ := view z
      have h := (L.computes (faces (.nil s) (.nil t) r)).points
      refine ⟨h,?_⟩
      intro W a b e
      obtain ⟨j,p,k⟩ := L.nil U t a
      refine ⟨j,p,?_,fun z l _ => k z l⟩
      obtain ⟨_,_,d⟩ := L.nil B s (M.comp (D.base.act r) a)
      exact (d _ (by erw [← M.assoc,h,M.assoc,p]; rfl)).trans (d _ e.symm).symm
    | .snoc x a => by
      intro z; obtain ⟨y,b,rfl⟩ := view z
      have h := (go x y).paste (L.square x y r a b)
      erw [L.head,L.head] at h
      exact h
  exact go w v

end RSTT.Descent.Coordinates.Basic
