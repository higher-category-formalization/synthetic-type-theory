import RezkComparison.Transport

/-! RS 10.8. Functors act on both fields of an isomorphism.
Path induction gives the comparison on arrows before using 10.2. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k e : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000


def pathNaturality (A D : Ty sig n m) (c d f x y i j e : Tm sig n m) :=
  Ty.path (hom D (f.app x) (f.app y)) (.postDiagram line f (pathArrow A c x y i e))
    (pathArrow D d (f.app x) (f.app y) j (.ap A D f x y e))

theorem pathNaturality_sub (A D : Ty sig n m) (c d f x y i j e : Tm sig n m)
    (σ : TSub sig n m l) :
    (pathNaturality A D c d f x y i j e).sub σ = pathNaturality (A.sub σ) (D.sub σ)
      (c.sub σ) (d.sub σ) (f.sub σ) (x.sub σ) (y.sub σ) (i.sub σ) (j.sub σ) (e.sub σ) := by
  rw [pathNaturality, Ty.sub, hom_sub, postDiagram_sub, pathArrow_sub, pathArrow_sub, Tm.ap_sub]
  rfl

def pathNaturalityForm (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (I : HasType B Γ i (isos A c x x))
    (J : HasType B Γ j (isos D d (f.app x) (f.app x))) (E : HasType B Γ e (.path A x y)) :
    IsType B Γ (pathNaturality A D c d f x y i j e) :=
  let t := mapEdge F (pathEdge S I E)
  .pathF t.arrow.regular.out t.arrow (pathEdge T J (F.ap E)).arrow

def pathNaturalityRefl (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) :
    Witness B Γ (pathNaturality A D c d f x x (identityIso S X).term
      (identityIso T (F.applyArrow X)).term (.refl x)) := by
  let m := F.applyArrow X
  let l := (onHomBeta F (pathEdge S (identityIso S X).typed (.introId X))).sym.trans
    (((onHom F X X).arrowCongr (pathArrowBeta S X)).trans
      ((onHomBeta F (idEdge X)).trans (mapIdentity F X)))
  let r := (idtoisoTyped T m m (identityIso T m).typed).arrowCongr (F.apBeta X)
  exact (l.trans ((Derivation.fstEq r).trans (pathArrowBeta T m)).sym).toPath

def theorem108Edge (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A)
    (E : HasType B Γ e (.path A x y)) :
    Witness B Γ (pathNaturality A D c d f x y (identityIso S X).term
      (identityIso T (F.applyArrow X)).term e) := by
  let r := pathDrop X
  have s := S.replace r
  have t := T.replace r
  have g := F.replace r
  have i := (identityIso S X).typed.replace r
  have j := (identityIso T (F.applyArrow X)).typed.replace r
  simp only [Judgment.sub, isSegal_sub, isos_sub, Ty.arrow_sub, Tm.sub] at s t g i j
  let M := pathNaturalityForm s t g i j X.genericPath
  have w := Witness.inductPath M (by
    simp only [pathNaturality_sub, Tm.drop_two, Ty.drop_two]
    exact pathNaturalityRefl S T F X) E
  simp only [pathNaturality_sub, Tm.drop_two, Ty.drop_two] at w
  exact w

def mapInverse (T : HasType B Γ d (isSegal D)) (F : HasType B Γ f (A.arrow D))
    (S : HasType B Γ c (isSegal A)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (U : HasType B Γ u (isos A c x y)) :
    Witness B Γ (bi D d (f.app x) (f.app y) (.postDiagram line f u.fst)) := by
  let r := common S (isoArrow X Y U) (isoData U)
  refine (r.map (postcompose F) T ?_).witness
  intro z a b Z p
  let h := p.typed.regular.out.openPath.2
  exact (p.ap (onHom F Z Z)).changeEnds
    (onHomBeta F ⟨Z,Z,h.1⟩) (onHomBeta F ⟨Z,Z,h.2⟩)

def mapIso (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (U : HasType B Γ u (isos A c x y)) :
    Witness B Γ (isos D d (f.app x) (f.app y)) :=
  (introIso T (mapEdge F (isoArrow X Y U)) (mapInverse T F S X Y U).typed).witness

def mapIsoBeta (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (U : HasType B Γ u (isos A c x y)) :
    TmEq B Γ (mapIso S T F X Y U).term.fst (.postDiagram line f u.fst)
      (hom D (f.app x) (f.app y)) :=
  introIsoBeta T (mapEdge F (isoArrow X Y U)) (mapInverse T F S X Y U).typed

def overArrowPath (p : HasType B Γ u (.sigma A P)) (q : HasType B Γ v (.sigma A P))
    (r : Path B Γ A u.fst v.fst) (h : Contr B Γ (P.sub (TSub.one v.fst))) :
    Path B Γ (.sigma A P) u v :=
  let k := p.regular.out.openSigma.2
  let l := Total.pairPath k r.typed (.snd p)
  let j := Total.fixedPair k (.fst q) (h.join (k.transport r.typed (.snd p)) (.snd q))
  (l.concat j).changeEnds (.sym (.sigmaEta p)) (.sym (.sigmaEta q))

def compareIso (w : WeakFunext B Γ) (S : HasType B Γ c (isSegal A))
    (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (p : HasType B Γ u (isos A c x y)) (q : HasType B Γ v (isos A c x y))
    (r : Path B Γ (hom A x y) u.fst v.fst) : Path B Γ (isos A c x y) u v := by
  refine overArrowPath p q r ?_
  rw [bi_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst]
  exact theorem102 w S (isoArrow X Y q) (isoData q)

def pathIso (S : HasType B Γ c (isSegal A)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (E : HasType B Γ e (.path A x y)) :
    HasType B Γ ((idtoiso A c x y (identityIso S X).term).app e) (isos A c x y) :=
  (idtoisoTyped S X Y (identityIso S X).typed).applyArrow E

def theorem108 (w : WeakFunext B Γ)
    (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (E : HasType B Γ e (.path A x y)) :
    Path B Γ (isos D d (f.app x) (f.app y))
      (mapIso S T F X Y (pathIso S X Y E)).term
      ((idtoiso D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term).app
        (.ap A D f x y e)) := by
  let p := pathIso S X Y E
  let q := pathIso T (F.applyArrow X) (F.applyArrow Y) (F.ap E)
  refine compareIso w T (F.applyArrow X) (F.applyArrow Y) (mapIso S T F X Y p).typed q ?_
  exact (mapIsoBeta S T F X Y p).toPath.concat (theorem108Edge S T F X E)

end RSTT.RezkComparison.Internal
