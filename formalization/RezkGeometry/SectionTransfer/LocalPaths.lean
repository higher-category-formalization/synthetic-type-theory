import GroupoidTransfer
import SectionTransfer.LocalIso
import SectionTransfer.LocalShape

/-! Discharge finite path and retraction obligations from actual Reedy sections. -/
namespace RSTT.Simplicial.Split.External.Real
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m l : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

theorem useArrow (t : IsType B Γ A) (q : IsType B Γ D)
    (r : Real M B Γ (A.arrow D)) (v : Real M B Γ A) : Real M B Γ D := by
  let h := t.arr q
  refine two q h t r v ?_
  let p := t.wk h
  have e := h.newest.wk p
  simp only [Judgment.sub,Ty.arrow_sub] at e
  exact (e.applyArrow p.newest).witness

theorem actPath (p : HasType B Γ f (A.arrow D)) (t : HasType B Γ x A) (q : HasType B Γ y A)
    (e : Real M B Γ (.path A x y)) : Real M B Γ (.path D (f.app x) (f.app y)) := by
  let h := Derivation.pathF t.regular.out t q
  let u := p.applyArrow t
  refine withTerm (.pathF u.regular.out u (p.applyArrow q)) h e ?_
  have z := h.newest
  rw [Ty.sub] at z
  rw [Ty.sub,Tm.sub,Tm.sub]
  exact z.witness.ap (p.wkArrow h)

theorem connect (t : HasType B Γ x A) (q : HasType B Γ y A)
    (e : Real M B Γ A.isContr) : Real M B Γ (.path A x y) := by
  let h := t.regular.out.isContr
  refine withTerm (.pathF t.regular.out t q) h e ?_
  have z := h.newest
  rw [Ty.isContr_sub] at z
  exact z.witness.join (t.wk h) (q.wk h)

theorem pairPath {P : Ty sig n (m+1)}
    (r : HasType B Γ u (.sigma A P)) (t : HasType B Γ v (.sigma A P))
    (e : TmEq B Γ u.fst v.fst A)
    (p : HasType B Γ v.snd (P.sub (TSub.one u.fst)))
    (k : Real M B Γ (.path (P.sub (TSub.one u.fst)) u.snd v.snd)) :
    Real M B Γ (.path (.sigma A P) u v) := by
  let h := Derivation.pathF p.regular.out (.snd r) p
  refine withTerm (.pathF r.regular.out r t) h k ?_
  have b := h.newest
  have x := r.wk h
  have y := t.wk h
  simp only [Ty.sub, Judgment.sub] at x y b ⊢
  refine pairPathEq x y (e.wk h) ?_
  rw [Ty.inst_sub] at b
  exact b.witness

theorem isoJoin (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A) (q : HasType B Γ y A)
    (r : HasType B Γ u (isos A c x y)) (t : HasType B Γ v (isos A c x y))
    (e : TmEq B Γ u.fst v.fst (hom A x y)) : Real M B Γ (.path (isos A c x y) u v) := by
  let h := (isosForm s p q).openSigma.2
  let b := (Derivation.snd t).conv (.tySym (h.fiberEq e))
  refine pairPath r t e b (connect (.snd r) b ?_)
  rw [bi_sub,Ty.drop_inst,Tm.drop_inst,Tm.drop_inst,Tm.drop_inst]
  exact inverseContr s (isoArrow p q r) (isoData r)

theorem totalJoin (s : HasType B Γ c (isSegal A)) (p : HasType B Γ x A)
    (q : HasType B Γ u (Internal.based A c x)) (r : HasType B Γ v (Internal.based A c x))
    (e : TmEq B Γ u.fst v.fst A) (k : TmEq B Γ u.snd.fst v.snd.fst (hom A x u.fst)) :
    Real M B Γ (.path (Internal.based A c x) u v) := by
  let b := (Derivation.snd r).conv (.tySym ((fromForm s p).fiberEq e))
  refine pairPath q r e b ?_
  rw [fromObj_inst]
  exact isoJoin s p (.fst q) (basedIso q) (basedRetarget r e.sym) k

theorem abstractEmpty {Y : Ty sig (n+1) m} {b : Tm sig (n+1) m}
    (d : ExtensionData B Γ (.empty I) K Y b)
    (r : Real M (B.over K) (Γ.ps .weaken) Y) : Real M B Γ (.ext (.empty I) K Y b) := by
  intro W e l
  obtain ⟨T,w⟩ := (M.result d.form).2 l
  cases w with
  | @ext _ _ _ _ _ _ _ _ _ _ U i b x y =>
    obtain ⟨v⟩ := atName r d.family (l.over d.ctx.wf K) x
    have u : Holds (B.over (.empty I)) .bot := genericMember (B := B) d.ctx.wf (.empty I)
    exact ⟨_,.ext i x y,⟨Extension.abstractBody ⟨v,Geometry.empty u (e.over (.empty I)).pts _ _⟩⟩⟩

theorem shapeExt {Y : Ty sig (n+1) m}
    (s : HasType B Γ f (.shapePi K Y)) (t : HasType B Γ g (.shapePi K Y))
    (p : Real M (B.over K) (Γ.ps .weaken) (.path Y f.openSection g.openSection)) :
    Real M B Γ (.path (.shapePi K Y) f g) := by
  let a := Ordinary.Relative.funextRule s t
  let z := a.typed.regular.out.openPi.1
  let q := Derivation.pathF s.regular.out s t
  have v := (Ordinary.Relative.basedPair s).fiber.instantiate t.regular.ctx t
  change IsType _ _ ((Ordinary.Relative.family (.empty I) K Y .abort f).sub (TSub.one g)) at v
  rw [Ordinary.Relative.family_inst] at v
  refine useArrow v q (useArrow z (v.arr q) (ofTerm a.typed)
    (relative46 (Ordinary.Relative.basedPair s).leftData)) (abstractEmpty v.openExt p)

def fixed (A : Ty sig n m) (f g : Tm sig n m) :=
  Ty.pi A (.path (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0))

theorem fixed_sub (σ : TSub sig n m l) :
    (fixed A f g).sub σ = fixed (A.sub σ) (f.sub σ) (g.sub σ) := by
  simp only [fixed,Ty.sub,Tm.sub,Ty.shift_sub,Tm.shift_sub,Tm.expand_sub]
  rfl

theorem byRetract (i : HasType B Γ f (A.arrow D)) (j : HasType B Γ g (D.arrow A))
    (e : Real M B (Γ.snoc A) (.path (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0)))
    (v : Real M B Γ D.isContr) : Real M B Γ A.isContr := by
  let a := i.regular.out.openPi.1
  let b := j.regular.out.openPi.1
  let t := Derivation.pathF (a.wk a) ((j.wkArrow a).applyArrow i.expand) a.newest
  let h : IsType B Γ (fixed A f g) := .piF a t
  let k := b.isContr.wk h
  refine two a.isContr h b.isContr (abstractPi a e) v ?_
  have p := h.newest.wk k
  simp only [Judgment.sub,fixed_sub] at p
  rw [Ty.isContr_sub A,Ty.isContr_sub (A.sub TSub.shift)]
  refine contractRetract ((i.wkArrow h).wkArrow k) ((j.wkArrow h).wkArrow k)
    p.expand.witness ?_
  unfold Contr
  rw [← Ty.isContr_sub,← Ty.isContr_sub]
  exact k.newest.witness

theorem retractBody {i j : Tm sig n (m+1)} (X : IsType B Γ A) (Y : IsType B Γ D)
    (I : HasType B (Γ.snoc A) i (D.sub TSub.shift))
    (J : HasType B (Γ.snoc D) j (A.sub TSub.shift))
    (p : Real M B (Γ.snoc A) (.path (A.sub TSub.shift) (j.sub (TSub.snoc TSub.shift i)) (.var 0)))
    (h : Real M B Γ D.isContr) : Real M B Γ A.isContr := by
  let f : HasType B Γ i.lam (A.arrow D) := .lam X I
  let g : HasType B Γ j.lam (D.arrow A) := .lam Y J
  have e := J.expandLam.replaceEq ((TypedSubst.shift X.extend).snoc I)
  rw [expand_snoc,Ty.sub_comp,TSub.shift_snoc] at e
  exact byRetract f g (ends p (((g.wkArrow X).arrowCongr I.expandLam).trans e).sym (.refl X.newest)) h

end
end RSTT.Simplicial.Split.External.Real
