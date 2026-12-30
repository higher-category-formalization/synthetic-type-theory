import GroupoidTransfer
import RezkComparison.FunctorIso
import RezkComparison.RepresentedData

/-! RS 10.7, 10.8 and 10.11 in every legal environment of the open
Reedy model. The comparison of whole isomorphisms uses the local
contraction of inverse data at the target arrow. -/
namespace RSTT.Simplicial.Split.External.Real
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D : Ty sig n m} {P : Ty sig n (m+1)}
  {x y c d f a b u v k e : Tm sig n m}
  {W V : Double.{u}} {ρ : Open.Env (stage B) m W}

/-- A single path through the chosen relative path display, with its
two endpoint evaluations and their restrictions to every parameter. -/
def RelativePath (M : Open.Model.{u} L) {n m : Nat} (B : Base (language L) n)
    (Γ : Ctx sig n m) (A : Ty sig n m) (x y : Tm sig n m) : Prop :=
  ∀ ⦃W : Double.{u}⦄ ⦃ρ : Open.Env (stage B) m W⦄, Legal (@M.table) Γ ρ →
    ∃ (T : FamilyAt W) (s t : T.Value) (p : Hom W (paths T.d).H),
      Named (@M.table) ρ A T ∧ Eval (@M.table) ρ x (T.elem s) ∧
      Eval (@M.table) ρ y (T.elem t) ∧ Split.Valid (paths T.d) ∧
      (paths T.d).q.comp p = Split.endpoints s t ∧
      ∀ {V : Double.{u}} (g : Hom V W),
        (paths T.d).source.comp (p.comp g) = s.map.comp g ∧
        (paths T.d).target.comp (p.comp g) = t.map.comp g

theorem readRelative (r : Real M B Γ (.path A x y)) : RelativePath M B Γ A x y := by
  intro W ρ l
  obtain ⟨_,h,⟨p⟩⟩ := r l
  cases h with
  | @path _ _ _ _ _ _ _ _ T s t h i j =>
    refine ⟨T,s,t,p.map,h,i,j,paths_valid T.d,p.lies,?_⟩
    intro V g
    exact ⟨congrArg (fun k => (Sec.drop T.d.p T.d.p).comp (Hom.comp k g)) p.lies,
      congrArg (fun k => (Sec.var T.d.p T.d.p).map.comp (Hom.comp k g)) p.lies⟩

theorem read107 (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P)
    (X : HasType B Γ x A) (E : HasType B Γ e (.path A x y))
    (U : HasType B Γ u (fiberAt P x)) :
    RelativePath M B Γ (fiberAt P y)
      (action C.proof.term (pathArrow A c x y (identityIso S X).term e) u)
      (.transport A P x y e u) :=
  readRelative (ofTerm (theorem107 S C X E U).typed)

theorem read108Edge (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (E : HasType B Γ e (.path A x y)) :
    RelativePath M B Γ (hom D (f.app x) (f.app y))
      (.postDiagram line f (pathArrow A c x y (identityIso S X).term e))
      (pathArrow D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term (.ap A D f x y e)) :=
  readRelative (ofTerm (theorem108Edge S T F X E).typed)

theorem overPath (p : HasType B Γ u (.sigma A P)) (q : HasType B Γ v (.sigma A P))
    (r : Path B Γ A u.fst v.fst) (h : Real M B Γ (P.sub (TSub.one v.fst)).isContr) :
    Real M B Γ (.path (.sigma A P) u v) := by
  let H := (Derivation.snd q).regular.out.isContr
  refine withTerm (.pathF p.regular.out p q) H h ?_
  have j := H.newest
  have z := r.wk H
  have b := p.wk H
  have a := q.wk H
  rw [Ty.isContr_sub, Ty.inst_sub] at j
  simp only [Judgment.sub, Ty.sub, Tm.sub] at b a z ⊢
  exact overArrowPath b a z j.witness

theorem read108 (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (E : HasType B Γ e (.path A x y)) :
    RelativePath M B Γ (isos D d (f.app x) (f.app y))
      (mapIso S T F X Y (pathIso S X Y E)).term
      ((idtoiso D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term).app
        (.ap A D f x y e)) := by
  let p := pathIso S X Y E
  let q := pathIso T (F.applyArrow X) (F.applyArrow Y) (F.ap E)
  let t := (mapIsoBeta S T F X Y p).toPath.concat (theorem108Edge S T F X E)
  refine readRelative (overPath (mapIso S T F X Y p).typed q t ?_)
  rw [bi_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst]
  exact inverseContr T (isoArrow (F.applyArrow X) (F.applyArrow Y) q) (isoData q)

theorem represented1011 (S : HasType B Γ c (isSegal A))
    (X : HasType B Γ a A) (Y : HasType B Γ b A) (K : HasType B Γ k (Represented.packed A a b)) :
    Real M B Γ (bi A c b a ((Yoneda.evid a).app (Represented.forward k))) :=
  ofTerm (Represented.result S X Y K).typed

theorem identify1011 (R : HasType B Γ c (rezk A))
    (X : HasType B Γ a A) (Y : HasType B Γ b A) (K : HasType B Γ k (Represented.packed A a b)) :
    RelativePath M B Γ A b a :=
  readRelative (ofTerm (Represented.identify R X Y K).typed)

/-- No syntactic term for the Rezk structure or the family of equivalences
is needed. Fill the two slots with their semantic sections. -/
theorem identifyAt (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (R : Real M B Γ (rezk A)) (K : Real M B Γ (Represented.packed A a b)) :
    RelativePath M B Γ A b a := by
  let t := rezkForm X.regular.out
  let q := Represented.packedForm X Y
  let z := q.wk t
  refine readRelative (two (.pathF X.regular.out Y X) t q R K ?_)
  have r := t.newest.wk z
  have h := z.newest
  let Δ := (Γ.snoc (rezk A)).snoc ((Represented.packed A a b).sub TSub.shift)
  change Derivation _ Δ _ at r h
  simp only [Judgment.sub, rezk_sub, Represented.packed_sub] at r h
  simp only [Ty.sub]
  exact Represented.identify r ((X.wk t).wk z) ((Y.wk t).wk z) h

end
end RSTT.Simplicial.Split.External.Real
