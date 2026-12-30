import Foundation.RSTT.Simplicial.Covariant.Covariance

/-!
# The square of initial endpoints (RS 8.5)

The comparison sends a line of pairs to its first projection together
with the second component at zero. Split its domain as a dependent
sum, keeping the actual comparison in the commuting triangle.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

namespace StartSquare

def lines (A : Ty sig n m) (P : Ty sig n (m+1)) := Ty.diagram line (.sigma A P)
def split (A : Ty sig n m) (P : Ty sig n (m+1)) := Ty.sigma (starts A P) (liftFamily P)
def view (f : Tm sig n m) := Tm.pair (f.firstSection line) (.snd (.eval f zero))
def read (f : Tm sig n m) := Tm.pair (view f) (f.secondSection line)
def glue (z : Tm sig n m) :=
  Tm.extLam line (.pair z.fst.fst.openSection z.snd.openSection)

theorem lines_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (lines A P).sub σ = lines (A.sub σ) (P.sub (TSub.lift σ)) := by
  rw [lines, Ty.diagram_sub, Ty.sub]; rfl

theorem split_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (split A P).sub σ = split (A.sub σ) (P.sub (TSub.lift σ)) := by
  rw [split, Ty.sub, starts_sub, liftFamily_sub]; rfl

theorem read_sub (f : Tm sig n m) (σ : TSub sig n m l) :
    (read f).sub σ = read (f.sub σ) := by
  simp only [read, view, Tm.firstSection, Tm.secondSection, Tm.sub, Tm.openSection_sub]

theorem glue_sub (z : Tm sig n m) (σ : TSub sig n m l) :
    (glue z).sub σ = glue (z.sub σ) := by
  simp only [glue, Tm.sub, Tm.openSection_sub]

def first (r : HasType B Γ f (lines A P)) : HasType B Γ (f.firstSection line) (.diagram line A) :=
  .shapeLam r.regular.ctx (.fst r.openSection)

def firstEq (r : HasType B Γ f (lines A P)) :
    TmEq (B.over line) (Γ.ps .weaken) (f.firstSection line).openSection f.openSection.fst
      (A.ps .weaken) :=
  Diagram.openBeta r.regular.ctx (.fst r.openSection)

def firstZero (r : HasType B Γ f (lines A P)) :
    TmEq B Γ (.eval (f.firstSection line) zero) (.fst (.eval f zero)) A := by
  have h := (firstEq r).atMember typedZero ⟨r.regular.ctx.wf, .truth⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at h
  exact h

def startField (r : HasType B Γ f (lines A P)) :
    HasType B Γ (.snd (.eval f zero)) ((initialFiber P).sub (TSub.one (f.firstSection line))) := by
  rw [initialFiber_inst]
  let k := lineStart r
  exact .conv (.snd k) (.tySym (k.regular.out.openSigma.2.fiberEq (firstZero r)))

def observe (r : HasType B Γ f (lines A P)) : HasType B Γ (view f) (starts A P) :=
  .pair (first r).regular.out (initialForm (lineStart r).regular.out.openSigma.2)
    (first r) (startField r)

def viewFst (r : HasType B Γ f (lines A P)) :
    TmEq B Γ (view f).fst (f.firstSection line) (.diagram line A) :=
  .fstBeta (first r).regular.out (initialForm (lineStart r).regular.out.openSigma.2)
    (first r) (startField r)

def viewSnd (r : HasType B Γ f (lines A P)) :
    TmEq B Γ (view f).snd (.snd (.eval f zero)) (fiberAt P (.eval (f.firstSection line) zero)) := by
  have e := Derivation.sndBetaOf (initialForm (lineStart r).regular.out.openSigma.2)
    (first r) (startField r)
  rw [initialFiber_inst] at e
  exact e

def body (r : HasType B Γ f (lines A P)) :
    HasType (B.over line) (Γ.ps .weaken) f.openSection.snd
      (through P (view f).fst.openSection) := by
  let y := r.openSection.regular.out.openSigma.2
  exact .conv (.snd r.openSection) (.tySym (y.fiberEq ((viewFst r).openEq.trans (firstEq r))))

def bottom (r : HasType B Γ f (lines A P)) :
    TmEq (B.over lo) (Γ.ps .weaken) f.openSection.snd ((view f).snd.ps .weaken)
      (through P (view f).fst.openSection) := by
  let w := r.regular.ctx.wf
  let v := (lineLow r).sndCongr
  let a := r.openSection.regular.out.openSigma.2
  let b := ((viewFst r).openEq.trans (firstEq r)).restrict (φ := lo) w ⟨.truth⟩
  let c := (viewFst r).openEq.restrict (φ := lo) w ⟨.truth⟩
  let k := (lineStart r).regular.out.openSigma.2
  let l := (k.rebase (.enter w lo)).fiberEq c
  let t := alongEq k (lineLow (first r))
  exact .trans (.eqConv v (.tySym ((a.restrict (φ := lo) w ⟨.truth⟩).fiberEq b)))
    (.eqConv ((viewSnd r).sym.rebase (.enter w lo)) (.tySym (.tyTrans l t)))

def second (r : HasType B Γ f (lines A P)) :
    HasType B Γ (f.secondSection line) ((liftFamily P).sub (TSub.one (view f))) := by
  rw [liftFamily_inst]
  let k := (lineStart r).regular.out.openSigma.2
  exact (lineAlong k (.fst (observe r)) (initial (observe r))).start.intro (body r) (bottom r)

def readTyped (r : HasType B Γ f (lines A P)) : HasType B Γ (read f) (split A P) :=
  .pair (observe r).regular.out (liftForm (lineStart r).regular.out.openSigma.2)
    (observe r) (second r)

def lift (v : HasType B Γ z (split A P)) :
    HasType B Γ z.snd (liftAt (through P z.fst.fst.openSection) z.fst.snd) := by
  have h := Derivation.snd v
  rw [liftFamily_inst] at h
  exact h

def baseLine (v : HasType B Γ z (split A P)) : HasType B Γ z.fst.fst (.diagram line A) :=
  .fst (.fst v)

def glueBody (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    HasType (B.over line) (Γ.ps .weaken) (.pair z.fst.fst.openSection z.snd.openSection)
      ((Ty.sigma A P).ps .weaken) :=
  let a := (baseLine v).openSection
  .pair a.regular.out (p.rebase (.enter v.regular.ctx.wf line)) a (lift v).openSection

def glueTyped (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    HasType B Γ (glue z) (lines A P) := .shapeLam v.regular.ctx (glueBody p v)

def glueRead (r : HasType B Γ f (lines A P)) :
    TmEq B Γ (glue (read f)) f (lines A P) := by
  let p := (lineStart r).regular.out.openSigma.2
  let w := r.regular.ctx
  let j := (Derivation.refl (readTyped r)).projectionsEq (observe r) (second r)
  let e := (Derivation.fstEq j.1).trans (viewFst r)
  have s := j.2
  rw [liftFamily_inst] at s
  let i := (lineAlong p (.fst (observe r)) (initial (observe r))).start
  let u := i.openIntro (body r) (bottom r)
  let g := glueBody p (readTyped r)
  let a := e.openEq.trans (firstEq r)
  let k := g.regular.out.openSigma.2
  let b := (s.openEq.trans u).eqConv (k.fiberEq (Derivation.fstEq j.1).openEq.sym)
  exact Diagram.eqOfOpen (glueTyped p (readTyped r)) r
    ((Diagram.openBeta w g).trans ((k.pairCongr a b).trans (.sym (.sigmaEta r.openSection))))

def fstGlue (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    TmEq B Γ ((glue z).firstSection line) z.fst.fst (.diagram line A) := by
  let w := v.regular.ctx
  let g := glueTyped p v
  let d := Diagram.openBeta w (glueBody p v)
  let e := d.projectionsEq (baseLine v).openSection (lift v).openSection
  exact Diagram.eqOfOpen (first g) (baseLine v) ((firstEq g).trans e.1)

def sndGlue (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    TmEq (B.over line) (Γ.ps .weaken) (glue z).openSection.snd z.snd.openSection
      (through P z.fst.fst.openSection) :=
  let d := Diagram.openBeta v.regular.ctx (glueBody p v)
  (d.projectionsEq (baseLine v).openSection (lift v).openSection).2

def startGlue (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    TmEq B Γ z.fst (view (glue z)) (starts A P) := by
  let w := v.regular.ctx
  let h := ((sndGlue p v).restrict (φ := lo) w.wf ⟨.truth⟩).trans ((lift v).openBoundary w.wf)
  have k := (h.eqConv (alongEq p (lineLow (baseLine v)))).atMember typedZero ⟨w.wf, .refl typedZero⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at k
  refine .trans (.sigmaEta (.fst v)) ((initialForm p).pairCongr (fstGlue p v).sym ?_)
  rw [initialFiber_inst]
  exact k.sym

def readGlue (p : IsType B (Γ.snoc A) P) (v : HasType B Γ z (split A P)) :
    TmEq B Γ (read (glue z)) z (split A P) := by
  let w := v.regular.ctx.wf
  let a := lift v
  let t := a.regular.out.openExt
  let h := (sndGlue p v).sym
  let e := (Derivation.extEta a).trans (t.congr h (a.openBoundary w))
  refine .sym (.trans (.sigmaEta v) ((liftForm p).pairCongr (startGlue p v) ?_))
  rw [liftFamily_inst]
  exact e

def domain (p : IsType B (Γ.snoc A) P) : IsType B Γ (lines A P) :=
  Diagram.form line (.sigmaF p.regular.ctx.openCtx.2 p)

def iso (p : IsType B (Γ.snoc A) P) :
    JudgmentalIso B Γ (lines A P) (split A P) (.lam (read (.var 0))) (.lam (glue (.var 0))) := by
  let t := domain p
  let s : IsType B Γ (split A P) := .sigmaF (startsForm p) (liftForm p)
  have a := t.newest
  have b := s.newest
  rw [lines_sub] at a
  rw [split_sub] at b
  refine .ofBodies ?_ ?_ ?_ ?_
  · rw [split_sub]; exact readTyped a
  · rw [lines_sub]; exact glueTyped (familyWk p s) b
  · rw [glue_sub, lines_sub]; exact glueRead a
  · rw [read_sub, split_sub]; exact readGlue (familyWk p s) b

def comparison : Tm sig n m := .lam (view (.var 0))

def projection (p : IsType B (Γ.snoc A) P) :
    Projection B Γ (lines A P) (starts A P) (liftFamily P)
      comparison (.lam (read (.var 0))) (.lam (glue (.var 0))) := by
  let t := domain p
  have v := t.newest
  rw [lines_sub] at v
  let a := observe v
  let b := readTyped v
  let u := familyWk p t
  let e := Derivation.fstBeta (startsForm u) (liftForm u) a (second v)
  have r := a.expandLam.trans (e.sym.trans (.fstEq b.expandLam.sym))
  constructor
  · exact iso p
  · apply Derivation.lam t
    rw [starts_sub]
    exact a
  · rw [starts_sub]
    exact r

def forward (c : Covariant B Γ A P) :
    Witness B Γ ((lines A P).isEquiv (starts A P) comparison) :=
  (projection c.family).equivalence c.proof.typed.expand.witness

def backward (p : IsType B (Γ.snoc A) P)
    (h : Witness B Γ ((lines A P).isEquiv (starts A P) comparison)) : Covariant B Γ A P :=
  ⟨p, ((projection p).fibers h).lam⟩

def homotopyFiber (p : IsType B (Γ.snoc A) P) (a : HasType B Γ z (starts A P)) :
    Witness B Γ ((liftAt (through P z.fst.openSection) z.snd).isEquiv
      ((lines A P).fiber (starts A P) comparison z)
      (Projection.inclusion (.lam (glue (.var 0))) z)) := by
  rw [← liftFamily_inst]
  exact (projection p).strictEquiv a

def fstMap : Tm sig n m := .lam (.fst (.var 0))

def sigmaProjection (p : IsType B (Γ.snoc A) P) :
    Projection B Γ (.sigma A P) A P fstMap .identity .identity := by
  let t := Derivation.sigmaF p.regular.ctx.openCtx.2 p
  have h := t.newest
  rw [Ty.sub] at h
  exact ⟨.ofBodies t.newest t.newest (.refl t.newest) (.refl t.newest),
    .lam t (.fst h), (Derivation.fst h).expandLam.trans (.fstEq t.newest.expandLam.sym)⟩

/-- Over each line f, the split pullback has the homotopy fiber of π at f(0).
This supplies the based path comparison for the pullback presentation used here. -/
def pullbackAt (p : IsType B (Γ.snoc A) P) (t : HasType B Γ f (.diagram line A)) :
    Witness B Γ (((initialFiber P).sub (TSub.one f)).isEquiv
      ((Ty.sigma A P).fiber A fstMap (.eval f zero))
      (Projection.inclusion .identity (.eval f zero))) := by
  rw [initialFiber_inst]
  exact (sigmaProjection p).strictEquiv (lineStart t)

/-- Computing the actual comparison at a line of pairs. -/
def computes (p : IsType B (Γ.snoc A) P) (r : HasType B Γ f (lines A P)) :
    TmEq B Γ (.app comparison f) (view f) (starts A P) := by
  have u := (domain p).newest
  rw [lines_sub] at u
  have e := (observe u).expandLam.replaceEq (.one r.regular.ctx r)
  rw [Tm.expand_inst, ← starts_sub, Ty.drop_inst] at e
  simp only [view, Tm.firstSection, Tm.sub, Tm.openSection_sub] at e
  exact e

end StartSquare
end RSTT.Simplicial.Segal
