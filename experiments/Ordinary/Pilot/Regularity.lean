import Pilot.Inversion

/-!
The last step of the argument. Regularity is a function on derivations.
Its input rules do not include the endpoint typings for (2.2) or (*).
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {p : Tope sig n}

def D.addHyp {z : J n m} (d : D B Γ z) (w : D B Γ .ctx)
    (hp : Form B.cube p) : D (B.add p) Γ z :=
  d.changeFaces (w.wf.cons hp) (fun _ i => Entails.hyp (w.wf.cons hp) (.tail _ i))

def Evidence (B : Base n) (Γ : Ctx n m) : J n m → Type
  | .ctx | .ty _ => Unit
  | .tm _ A => D B Γ (.ty A)
  | .te A C => D B Γ (.ty A) × D B Γ (.ty C)
  | .eq a b A => D B Γ (.ty A) × D B Γ (.tm a A) × D B Γ (.tm b A)

structure Regular (B : Base n) (Γ : Ctx n m) (z : J n m) where
  ctx : D B Γ .ctx
  out : Evidence B Γ z

def D.regular {n m : Nat} {B : Base n} {Γ : Ctx n m} {z : J n m}
    (d : D B Γ z) : Regular B Γ z :=
  match d with
  | .nil h => ⟨.nil h, ()⟩
  | .snoc w f => ⟨.snoc w f, ()⟩
  | .unitF w => ⟨w, ()⟩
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
    let f := D.pathEq (.tyRefl r.out.1) e e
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
  | .point hs ht e a =>
    let r := a.regular
    let fit := r.ctx.cross hs ht e
    let left := MapB.single e.regular.1 hs
    let right := MapB.single e.regular.1 ht
    let f := r.out.compareTy hs ht e
    ⟨fit.target, r.out.rebase left, a.rebase left,
      .conv ((a.rebase right).changeCtx fit) (.tySym f)⟩
  | .star a tail e =>
    let r := e.regular
    let w := (tail.base r.ctx).openCtx.1
    let fit := tail.fit (.one w a) r.ctx
    ⟨fit.target, r.out.1.replace fit, r.out.2.1.replace fit, r.out.2.2.replace fit⟩

end Pilot
