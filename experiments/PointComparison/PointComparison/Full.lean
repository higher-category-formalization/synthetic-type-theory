import Foundation.RSTT.Displayed.Derived.Extension.ProductFaces

/-!
# The middle object on full cubes in system A

Specialize the computation and currying proofs of the pinned product
modules. The new steps are cutFull and the empty-boundary argument.
-/
namespace RSTT.Displayed.ProductOrder

variable {S : Signature} {T : Theory S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

/-- Cut the target face before any application of the whole-cube rule. -/
def cutFull {U : Base T k} {ρ : PSub S k (n+1)}
    (h : BaseMap U (B.over ψ) ρ) (j : Shape.Inclusion T (.full I) ψ) :
    BaseMap U (B.up I) ρ :=
  let w := h.wf.tail
  let p := includeMember (B := B.up I) j (.var 0) ⟨w, .truth⟩
  ⟨h.typed, w, fun r i => p.cut (h.faces r i)⟩

def fullRect {S : Signature} {T : Theory S} {I J K : Cube S} {ψ : Shape I} {ζ : Shape J}
    (o : ProductOrder I J K) (j : Shape.Inclusion T (.full I) ψ)
    (l : Shape.Inclusion T (.full J) ζ) :
    Shape.Inclusion T (.full K) (o.rect ψ ζ) := by
  cases o
  · exact Shape.Inclusion.trans ⟨.conj .truth .truth⟩ (j.product l)
  · exact Shape.Inclusion.trans ⟨.conj .truth .truth⟩ (l.product j)

private theorem single_lift (ρ : PSub S n k) (x : Point S k) :
    PSub.comp (PSub.lift ρ) (.single x) = Fin.cases x ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Point.weaken_single _ _

private theorem visit_outer (ρ : PSub S n k) (x y : Point S k) :
    PSub.comp (Fin.cases (y.subst .weaken) (PSub.lift ρ)) (.single x) =
      Fin.cases y (Fin.cases x ρ) := by
  funext i
  cases i using Fin.cases with
  | zero => exact Point.weaken_single _ _
  | succ i => exact congrFun (single_lift ρ x) i

/-- Vary the outer point first. The second comparison needs conversion
back from the intermediate fiber to the initial one. -/
def compareFamily {U : Base T k} {ρ : PSub S n k} {x x' y y' : Point S k}
    {A : Ty S (n+2) m}
    (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A)
    (first : Shape.Inclusion T (.full I) ψ) (second : Shape.Inclusion T (.full J) ζ)
    (h : BaseMap B U ρ)
    (hx : Typed U.cube x I) (hy : Typed U.cube y J)
    (hx' : Typed U.cube x' I) (hy' : Typed U.cube y' J)
    (p : Holds U (ψ.atPoint x)) (q : Holds U (ζ.atPoint y))
    (ex : Holds U (.eq x' x)) (ey : Holds U (.eq y' y)) :
    TyEq U (Γ.ps ρ) (A.ps (Fin.cases y (Fin.cases x ρ))) (A.ps (Fin.cases y' (Fin.cases x' ρ))) ×
    (∀ {b}, HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A →
    TmEq U (Γ.ps ρ) (b.ps (Fin.cases y (Fin.cases x ρ)))
      (b.ps (Fin.cases y' (Fin.cases x' ρ))) (A.ps (Fin.cases y (Fin.cases x ρ)))) := by
  let p' : Holds U (ψ.atPoint x') := ⟨h.wf, ψ.transport hx ex.proof.symm p.proof⟩
  let i := BaseMap.enter (B := U) h.wf ψ
  let f := (h.over ψ).assign (hy.subst i.typed) (i.holdsAt q)
  let g := (h.assign hx' p').over ζ
  let l : Holds U (.eq x x') := ⟨h.wf, ex.proof.symm⟩
  let r : Holds U (.eq y y') := ⟨h.wf, ey.proof.symm⟩
  have c := d.compareAlong (cutFull f first) hx hx' l
  have c' := d.compareAlong (cutFull g second) hy hy' r
  rw [visit_outer, visit_outer, Ctx.ps_comp, Ctx.ps_comp] at c
  rw [single_lift, single_lift, Ctx.ps_comp, Ctx.ps_comp] at c'
  refine ⟨.tyTrans c c', fun {_} t => ?_⟩
  have a := t.compareTerm (cutFull f first) hx hx' l
  have b' := t.compareTerm (cutFull g second) hy hy' r
  rw [visit_outer, visit_outer, Ctx.ps_comp, Ctx.ps_comp] at a
  rw [single_lift, single_lift, Ctx.ps_comp, Ctx.ps_comp] at b'
  exact .trans a (.eqConv b' (.tySym c))

variable (o : ProductOrder I J K)

private theorem recon (n : Nat) :
    PSub.comp (o.pairSub (n := n)) o.projSub =
      Fin.cases (o.pack (o.outer (.var 0)) (o.inner (.var 0))) PSub.weaken := by
  funext i
  cases i using Fin.cases <;> cases o <;> rfl

private theorem components (n : Nat) :
    PSub.comp (o.projSub (n := n)) o.pairSub =
      Fin.cases (o.inner (o.pack (.var 1) (.var 0)))
        (Fin.cases (o.outer (o.pack (.var 1) (.var 0))) (PSub.comp .weaken .weaken)) := by
  funext i
  cases i using Fin.cases with
  | zero => cases o <;> rfl
  | succ i => cases i using Fin.cases <;> cases o <;> rfl

private theorem restore (n : Nat) :
    (Fin.cases (.var 0) (Fin.cases (.var 1) (PSub.comp .weaken .weaken)) :
      PSub S (n+2) (n+2)) = Point.var := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

def betaFamily {A : Ty S (n+2) m}
    (first : Shape.Inclusion T (.full I) ψ) (second : Shape.Inclusion T (.full J) ζ)
    (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A)
    (w : WF B.cube B.faces) :
    TyEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A ((A.ps o.projSub).ps o.pairSub) ×
    (∀ {b}, HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A →
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b
      ((b.ps o.projSub).ps o.pairSub) A) := by
  let i := BaseMap.enter (B := B) w ψ
  let j := BaseMap.enter (B := B.over ψ) i.wf ζ
  let U := (B.over ψ).over ζ
  have x : Typed U.cube (.var 1) I := .var 1
  have y : Typed U.cube (.var 0) J := .var 0
  have e := compareFamily d first second (i.comp j) x y (o.fst (o.typed x y)) (o.snd (o.typed x y))
    (j.holdsAt (genericMember w ψ)) (genericMember i.wf ζ)
    (o.beta₁ j.wf x y) (o.beta₂ j.wf x y)
  constructor
  · have r := e.1
    rw [restore, Ty.ps_id] at r
    rw [Ctx.ps_comp, Ty.ps_comp, components]
    exact r
  · intro b t
    have r := e.2 t
    rw [restore, Tm.ps_id, Ty.ps_id] at r
    rw [Ctx.ps_comp, Tm.ps_comp, components]
    exact r

def betaTerm {A : Ty S (n+2) m} {b : Tm S (n+2) m}
    (first : Shape.Inclusion T (.full I) ψ) (second : Shape.Inclusion T (.full J) ζ)
    (d : HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A)
    (w : WF B.cube B.faces) :
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b
      ((b.ps o.projSub).ps o.pairSub) A :=
  (o.betaFamily first second d.regular.out w).2 d

private theorem recover (n : Nat) :
    (Fin.cases (.var 0) PSub.weaken : PSub S (n+1) (n+1)) = Point.var := by
  funext i
  cases i using Fin.cases <;> rfl

def etaType (j : Shape.Inclusion T (.full K) δ)
    (d : IsType (B.over δ) (Γ.ps .weaken) X) (w : WF B.cube B.faces) :
    TyEq (B.over δ) (Γ.ps .weaken) X ((X.ps o.pairSub).ps o.projSub) := by
  have e := d.compareAlong (cutFull ((BaseMap.enter (B := B) w δ).over δ) j)
    (.var 0) (o.typed (o.fst (.var 0)) (o.snd (.var 0)))
    (o.eta (B := B.over δ) (BaseMap.enter w δ (B := B)).wf (.var 0))
  rw [single_lift, single_lift, recover, Ctx.ps_id, Ty.ps_id] at e
  rw [Ty.ps_comp, recon]
  exact e

def etaTerm (j : Shape.Inclusion T (.full K) δ)
    (d : HasType (B.over δ) (Γ.ps .weaken) a X) (w : WF B.cube B.faces) :
    TmEq (B.over δ) (Γ.ps .weaken) a ((a.ps o.pairSub).ps o.projSub) X := by
  have e := d.compareTerm (cutFull ((BaseMap.enter (B := B) w δ).over δ) j)
    (.var 0) (o.typed (o.fst (.var 0)) (o.snd (.var 0)))
    (o.eta (B := B.over δ) (BaseMap.enter w δ (B := B)).wf (.var 0))
  rw [single_lift, single_lift, recover, Ctx.ps_id, Tm.ps_id, Ty.ps_id] at e
  rw [Tm.ps_comp, recon]
  exact e

end RSTT.Displayed.ProductOrder

namespace RSTT.Displayed.ProductExtension

variable {S : Signature} {T : Theory S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

variable (h : ProductExtension B Γ o φ ψ χ ζ δ X a)

variable (i : Shape.Inclusion T (.full I) ψ) (j : Shape.Inclusion T (.full J) ζ)
  (empty : Shape.Inclusion T δ (.empty K))

include h i j

def body (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    HasType (B.over (o.rect ψ ζ)) (Γ.ps .weaken) (g.openSection.openSection.ps o.projSub) X :=
  .conv (project v.openSection.openSection h.ctx.wf o) (.tySym (o.etaType (o.fullRect i j) h.family h.ctx.wf))

include empty

def backwardBoundary (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    TmEq (B.over δ) (Γ.ps .weaken) (g.openSection.openSection.ps o.projSub) a X := by
  let b := includeMember empty (.var 0) (genericMember h.ctx.wf δ (B := B))
  let x := (h.body i j v).restrict h.ctx.wf h.inclusion
  exact .trans (.abortEq b x) (.sym (.abortEq b h.boundary))

def backward (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    HasType B Γ (uncurry o ψ ζ g) (.ext δ (o.rect ψ ζ) X a) :=
  h.intro (h.body i j v) (h.backwardBoundary i j empty v)

def backwardForward (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    TmEq B Γ (uncurry o ψ ζ (curry o ψ ζ f)) f (.ext δ (o.rect ψ ζ) X a) :=
  let w := h.ctx.wf
  let l := project (h.openCurry u) w o
  let r := o.etaTerm (o.fullRect i j) u.openSection w
  let e := Derivation.trans (.eqConv l (.tySym (o.etaType (o.fullRect i j) h.family w))) (.sym r)
  .trans (h.congr e (h.backwardBoundary i j empty (h.forward u))) (.sym (.extEta u))

def forwardBackward (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    TmEq B Γ (curry o ψ ζ (uncurry o ψ ζ g)) g (iterated o φ ψ χ ζ X a) :=
  let w := h.ctx.wf
  let u := h.backward i j empty v
  let l := pair (h.openIntro (h.body i j v) (h.backwardBoundary i j empty v)) w
  let r := o.betaTerm i j v.openSection.openSection w
  let e := Derivation.trans l (.sym r)
  let t := (h.innerData.congr e (h.innerBoundary u)).trans (.sym (.extEta v.openSection))
  .trans (h.outerData.congr t (h.outerBoundary u)) (.sym (.extEta v))

omit i j empty in
def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    ProductExtension B (Γ.snoc W) o φ ψ χ ζ δ (X.sub TSub.shift) (a.sub TSub.shift) :=
  ⟨(h.form.weaken w).openExt, h.first, h.second, h.side, h.base, h.cover⟩

omit h i j empty in
theorem iterated_shift (o : ProductOrder I J K) (φ ψ : Shape I) (χ ζ : Shape J)
    (X : Ty S (n+1) m) (a : Tm S (n+1) m) :
    (iterated o φ ψ χ ζ X a).sub TSub.shift =
      iterated o φ ψ χ ζ (X.sub TSub.shift) (a.sub TSub.shift) := by
  simp only [iterated, innerTy, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]
  rfl

omit h i j empty in
theorem curry_sub (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J)
    (f : Tm S n m) (σ : TSub S n m k) :
    (curry o ψ ζ f).sub σ = curry o ψ ζ (f.sub σ) := by
  simp only [curry, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

omit h i j empty in
theorem uncurry_sub (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J)
    (g : Tm S n m) (σ : TSub S n m k) :
    (uncurry o ψ ζ g).sub σ = uncurry o ψ ζ (g.sub σ) := by
  simp only [uncurry, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

/-- The center of Theorem 4.2 maps to either side. -/
def fullIso : JudgmentalIso B Γ (.ext δ (o.rect ψ ζ) X a) (iterated o φ ψ χ ζ X a)
    (.lam (curry o ψ ζ (.var 0))) (.lam (uncurry o ψ ζ (.var 0))) := by
  let l := Derivation.snoc h.ctx h.form
  let r := Derivation.snoc h.ctx h.outerData.form
  let u := Derivation.var l 0
  have v : HasType B _ (.var 0) ((iterated o φ ψ χ ζ X a).sub TSub.shift) := .var r 0
  rw [iterated_shift] at v
  refine JudgmentalIso.ofBodies ?_ ((h.weaken r).backward i j empty v) ?_ ?_
  · rw [iterated_shift]
    exact (h.weaken l).forward u
  · rw [uncurry_sub]
    exact (h.weaken l).backwardForward i j empty u
  · rw [curry_sub, iterated_shift]
    exact (h.weaken r).forwardBackward i j empty v

omit h i j empty in
def emptyProduct (T : Theory S) (I J : Cube S) :
    Shape.Inclusion T (pushoutProduct (.empty I) (.full I) (.empty J) (.full J))
      (.empty (.prod I J)) :=
  .fromUnion ⟨.left (.hyp .here (.conj .bot .top))⟩
    ⟨.right (.hyp .here (.conj .top .bot))⟩

omit h i j empty in
/-- A concrete instance needs only the well-formed family over the full rectangle. -/
def fullCurry (w : WFContext B Γ)
    (c : IsType (B.over ((Shape.full I).product (.full J))) (Γ.ps .weaken) X) :
    let p := Shape.full I
    let q := Shape.full J
    let l := Shape.empty I
    let r := Shape.empty J
    JudgmentalIso B Γ (.ext (pushoutProduct l p r q) (p.product q) X .abort)
      (iterated .direct l p r q X .abort)
      (.lam (curry .direct p q (.var 0))) (.lam (uncurry .direct p q (.var 0))) := by
  let e := emptyProduct T I J
  let l := Shape.Inclusion.ofEmpty (T := T) (.full I)
  let r := Shape.Inclusion.ofEmpty (T := T) (.full J)
  let j := Shape.Inclusion.fromUnion (l.product (.refl (.full J))) ((Shape.Inclusion.refl (.full I)).product r)
  let b := Derivation.abort (includeMember e (.var 0) (genericMember w.wf _ (B := B)))
    (c.restrict w.wf j)
  exact (direct l r w c b).fullIso (.refl _) (.refl _) e

end RSTT.Displayed.ProductExtension
