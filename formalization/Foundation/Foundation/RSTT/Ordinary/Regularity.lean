import Foundation.RSTT.Ordinary.Inversion

/-!
The last step of the argument. Regularity is a function on derivations.
Its input rules do not include the endpoint typings for (2.2) or (*).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {p : Tope S n}

def Derivation.addHyp {z : Judgment S n m} (d : Derivation B Γ z) (w : Derivation B Γ .ctx)
    (hp : Form B.cube p) : Derivation (B.add p) Γ z :=
  d.changeFaces (w.wf.cons hp) (fun _ i => bySlot (w.wf.cons hp) (.there i))

def Evidence (B : Base T n) (Γ : Ctx S n m) : Judgment S n m → Type
  | .ctx | .ty _ => Unit
  | .tm _ A => Derivation B Γ (.ty A)
  | .te A C => Derivation B Γ (.ty A) × Derivation B Γ (.ty C)
  | .eq a b A => Derivation B Γ (.ty A) × Derivation B Γ (.tm a A) × Derivation B Γ (.tm b A)

structure Regular (B : Base T n) (Γ : Ctx S n m) (z : Judgment S n m) where
  ctx : Derivation B Γ .ctx
  out : Evidence B Γ z

set_option maxHeartbeats 3000000 in
def Derivation.regular {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) : Regular B Γ z :=
  match d with
  | .nil h => ⟨.nil h, ()⟩
  | .snoc w f => ⟨.snoc w f, ()⟩
  | .unitF w | .symbolF _ w _ _ => ⟨w, ()⟩
  | .symbolEq _ a b _ _ => ⟨a.regular.ctx, a, b⟩
  | .pathF f _ _ => ⟨f.regular.ctx, ()⟩
  | .piF a _ => ⟨a.regular.ctx, ()⟩
  | .sigmaF a _ => ⟨a.regular.ctx, ()⟩
  | .lam a b => ⟨a.regular.ctx, .piF a b.regular.out⟩
  | .app f x =>
    let r := f.regular
    ⟨r.ctx, r.out.openPi.2.instantiate r.ctx x⟩
  | .pair a p _ _ => ⟨a.regular.ctx, .sigmaF a p⟩
  | .fst w =>
    let r := w.regular
    ⟨r.ctx, r.out.openSigma.1⟩
  | .snd w =>
    let r := w.regular
    ⟨r.ctx, r.out.openSigma.2.instantiate r.ctx (.fst w)⟩
  | .piEq a e g =>
    let r := e.regular
    let pq := g.regular.out
    let q := pq.2.changeDomain r.ctx a r.out.2 e
    ⟨r.ctx, .piF a pq.1, .piF r.out.2 q⟩
  | .sigmaEq a e g =>
    let r := e.regular
    let pq := g.regular.out
    let q := pq.2.changeDomain r.ctx a r.out.2 e
    ⟨r.ctx, .sigmaF a pq.1, .sigmaF r.out.2 q⟩
  | .reflEq e =>
    let r := e.regular
    let x := r.out.2.1
    let f := Derivation.pathEq (.tyRefl r.out.1) e e
    ⟨r.ctx, .pathF r.out.1 x x, .introId x, .conv (.introId r.out.2.2) (.tySym f)⟩
  | .lamEq a e =>
    let r := e.regular
    ⟨a.regular.ctx, .piF a r.out.1, .lam a r.out.2.1, .lam a r.out.2.2⟩
  | .appEq e x h =>
    let r := e.regular
    let ab := x.regular.out.2
    ⟨r.ctx, r.out.1.openPi.2.instantiate r.ctx ab.1,
      .app r.out.2.1 ab.1, .conv (.app r.out.2.2 ab.2) (.tySym h)⟩
  | .pairEq a p x y h =>
    let ab := x.regular.out.2
    let cd := y.regular.out.2
    ⟨a.regular.ctx, .sigmaF a p, .pair a p ab.1 cd.1, .pair a p ab.2 (.conv cd.2 h)⟩
  | .fstEq e =>
    let r := e.regular
    ⟨r.ctx, r.out.1.openSigma.1, .fst r.out.2.1, .fst r.out.2.2⟩
  | .sndEq e h =>
    let r := e.regular
    ⟨r.ctx, r.out.1.openSigma.2.instantiate r.ctx (.fst r.out.2.1),
      .snd r.out.2.1, .conv (.snd r.out.2.2) (.tySym h)⟩
  | .piBeta a b x =>
    let r := b.regular
    let w := r.ctx.openCtx.1
    ⟨w, r.out.instantiate w x, .app (.lam a b) x, b.replace (.one w x)⟩
  | .piEta f =>
    let r := f.regular
    let a := r.out.openPi.1
    ⟨r.ctx, r.out, f, .lam a (f.etaBody (.snoc r.ctx a))⟩
  | .fstBeta a p x y =>
    ⟨a.regular.ctx, a, .fst (.pair a p x y), x⟩
  | .sndBeta a p x y h =>
    let w := a.regular.ctx
    ⟨w, p.instantiate w x, .conv (.snd (.pair a p x y)) h, y⟩
  | .sigmaEta w =>
    let r := w.regular
    let f := r.out.openSigma
    ⟨r.ctx, r.out, w, .pair f.1 f.2 (.fst w) (.snd w)⟩
  | .var w i => ⟨w, w.lookup i⟩
  | .unit w => ⟨w, .unitF w⟩
  | .idElim r _ _ => ⟨r.regular.ctx, r⟩
  | .jBeta r a d =>
    let z := d.regular
    ⟨z.ctx, z.out, (Derivation.idElim r a d).applyJ a (.introId a), d⟩
  | .jEq r e a f d =>
    let h := r.regular
    let x := a.regular.out.2
    let y := d.regular.out.2
    ⟨h.ctx, h.out.1, .idElim h.out.1 x.1 y.1,
      .conv (.idElim h.out.2 (.conv x.2 e) (.conv y.2 f)) (.tySym r)⟩
  | .introId x =>
    let r := x.regular
    ⟨r.ctx, .pathF r.out x x⟩
  | .conv _ e =>
    let r := e.regular
    ⟨r.ctx, r.out.2⟩
  | .tyRefl f => ⟨f.regular.ctx, f, f⟩
  | .tySym e =>
    let r := e.regular
    ⟨r.ctx, r.out.2, r.out.1⟩
  | .tyTrans e g =>
    let r := e.regular
    ⟨r.ctx, r.out.1, g.regular.out.2⟩
  | .pathEq e a b =>
    let r := e.regular
    let x := a.regular.out.2
    let y := b.regular.out.2
    ⟨r.ctx, .pathF r.out.1 x.1 y.1, .pathF r.out.2 (.conv x.2 e) (.conv y.2 e)⟩
  | .refl x =>
    let r := x.regular
    ⟨r.ctx, r.out, x, x⟩
  | .sym e =>
    let r := e.regular
    ⟨r.ctx, r.out.1, r.out.2.2, r.out.2.1⟩
  | .trans e g =>
    let r := e.regular
    ⟨r.ctx, r.out.1, r.out.2.1, g.regular.out.2.2⟩
  | .eqConv e f =>
    let r := e.regular
    ⟨r.ctx, f.regular.out.2, .conv r.out.2.1 f, .conv r.out.2.2 f⟩
  | .abort _ c => ⟨c.regular.ctx, c⟩
  | .abortEq h x =>
    let r := x.regular
    ⟨r.ctx, r.out, x, .abort h r.out⟩
  | .glue _ c _ _ _ => ⟨c.regular.ctx, c⟩
  | .betaL hp u c x y e => ⟨c.regular.ctx, c, .glue u c x y e, x.cut hp⟩
  | .betaR hq u c x y e => ⟨c.regular.ctx, c, .glue u c x y e, y.cut hq⟩
  | .eta u x =>
    let r := x.regular
    ⟨r.ctx, r.out, x, .glue u r.out (x.addHyp r.ctx (leftForm u))
      (x.addHyp r.ctx (rightForm u)) (.refl (x.addHyp r.ctx (overlapForm u)))⟩
  | .glueEq u c x y e f =>
    let a := x.regular.out.2
    let b := y.regular.out.2
    ⟨c.regular.ctx, c, .glue u c a.1 b.1 e, .glue u c a.2 b.2 f⟩
  | .extF _ w _ _ => ⟨w, ()⟩
  | .extIntro j w c a _ _ => ⟨w, .extF j w c a⟩
  | .evalAt f hs u _ =>
    let r := f.regular
    ⟨r.ctx, r.out.openExt.family.atMember hs u⟩
  | .boundary f hs u =>
    let r := f.regular
    let g := r.out.openExt
    let v := includeMember g.inclusion hs u
    let c := g.family.atMember hs v
    ⟨r.ctx, c, .evalAt f hs v c, g.boundary.atMember hs u⟩
  | .extBeta j w c a b r hs u =>
    let g := c.atMember hs u
    ⟨w, g, .evalAt (.extIntro j w c a b r) hs u g, b.atMember hs u⟩
  | .extEta f =>
    let r := f.regular
    ⟨r.ctx, r.out, f, r.out.openExt.expand f⟩
  | .extEq j w c a =>
    let g := c.regular.out
    let h := a.regular.out
    ⟨w, .extF j w g.1 h.2.1, .extF j w g.2 (.conv h.2.2 (c.restrict w.wf j))⟩
  | .extLamEq j w c a b r =>
    let h := b.regular.out.2
    let r' := Derivation.trans (.sym (b.restrict w.wf j)) r
    ⟨w, .extF j w c a, .extIntro j w c a h.1 r, .extIntro j w c a h.2 r'⟩
  | .evalEq e hs u =>
    let r := e.regular
    let c := r.out.1.openExt.family.atMember hs u
    ⟨r.ctx, c, .evalAt r.out.2.1 hs u c, .evalAt r.out.2.2 hs u c⟩
  | .point hs ht e a =>
    let r := a.regular
    let fit := r.ctx.cross hs ht e
    let left := BaseMap.single e.context hs
    let right := BaseMap.single e.context ht
    let f := r.out.compareTy hs ht e
    ⟨fit.target, r.out.rebase left, a.rebase left,
      .conv ((a.rebase right).changeCtx fit) (.tySym f)⟩
  | .pointOn hs ht u v e a =>
    let r := a.regular
    let fit := (r.ctx.compareCtxOn hs ht u v e).fit
    let left := BaseMap.member hs u
    let right := BaseMap.member ht v
    let f := r.out.compareOn hs ht u v e
    ⟨fit.target, r.out.rebase left, a.rebase left,
      .conv ((a.rebase right).changeCtx fit) (.tySym f)⟩
  | .star a tail e =>
    let r := e.regular
    let w := (tail.base r.ctx).openCtx.1
    let fit := tail.fit (.one w a) r.ctx
    ⟨fit.target, r.out.1.replace fit, r.out.2.1.replace fit, r.out.2.2.replace fit⟩

/-- Figure 4 application with just the three displayed inputs. -/
def Derivation.extApp {I : Cube S} {φ ψ : Shape I} {s : Point S n} {F : Ty S (n+1) m}
    {a : Tm S (n+1) m} {f : Tm S n m}
    (d : HasType B Γ f (.ext φ ψ F a)) (t : Typed B.cube s I)
    (h : Holds B (ψ.atPoint s)) : HasType B Γ (.eval f s) (F.ps (.single s)) :=
  .evalAt d t h (d.regular.out.openExt.family.atMember t h)

end RSTT.Ordinary
