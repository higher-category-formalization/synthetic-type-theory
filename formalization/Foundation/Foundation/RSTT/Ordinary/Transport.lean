import Foundation.RSTT.Ordinary.Morphism

namespace RSTT.Ordinary.Replacement
variable {S : Signature} {T : Language S} {E : List (Arity S)} {θ : Replacement S}

set_option maxHeartbeats 3500000 in
/-- Transport on all five primitive judgments. -/
def Typed.translate (H : Typed T E θ) {n m} {B : Base T n} {Γ : Ctx S n m}
    {z : Judgment S n m} (d : Derivation B Γ z) : Result θ E B Γ z :=
  match d with
  | .nil h => ⟨.nil h,
      fun _ eq => nomatch eq⟩
  | .snoc w a => ⟨.snoc (H.translate w).out (H.translate a).out,
      fun _ eq => nomatch eq⟩
  | .var w i => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    simp only [Judgment.inst, Ctx.inst_lookup, Tm.inst] at w' ⊢
    exact .var w' i
  | .symbolF e w f u => formation H e (H.translate w) f (fun j => H.translate (u j))
  | .symbolEq e l r h u => comparison H e (H.translate l) (H.translate r) h (fun j => H.translate (u j))
  | .unitF w => ⟨.unitF (H.translate w).out,
      fun _ eq => nomatch eq⟩
  | .pathF c x y => ⟨.pathF (H.translate c).out (H.translate x).out (H.translate y).out,
      fun _ eq => nomatch eq⟩
  | .piF a p => ⟨.piF (H.translate a).out (H.translate p).out,
      fun _ eq => nomatch eq⟩
  | .sigmaF a p => ⟨.sigmaF (H.translate a).out (H.translate p).out,
      fun _ eq => nomatch eq⟩
  | .lam a b => ⟨.lam (H.translate a).out (H.translate b).out,
      fun _ eq => nomatch eq⟩
  | .app f x => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have f' := (H.translate f).out
    have x' := (H.translate x).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Tm.inst, Ty.inst] at f' x' ⊢
    exact .app f' x'
  | .pair a p x y => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have p' := (H.translate p).out
    have x' := (H.translate x).out
    have y' := (H.translate y).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Ctx.inst, Tm.inst, Ty.inst] at a' p' x' y' ⊢
    exact .pair a' p' x' y'
  | .fst w => ⟨.fst (H.translate w).out,
      fun _ eq => nomatch eq⟩
  | .snd w => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Tm.inst, Ty.inst] at w' ⊢
    exact .snd w'
  | .piEq a e g => ⟨.piEq (H.translate a).out (H.translate e).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .sigmaEq a e g => ⟨.sigmaEq (H.translate a).out (H.translate e).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .reflEq e => ⟨.reflEq (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .lamEq a b => ⟨.lamEq (H.translate a).out (H.translate b).out,
      fun _ eq => nomatch eq⟩
  | .appEq e x h => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have e' := (H.translate e).out
    have x' := (H.translate x).out
    have h' := (H.translate h).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Tm.inst, Ty.inst] at e' x' h' ⊢
    exact .appEq e' x' h'
  | .pairEq a p x y h => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have p' := (H.translate p).out
    have x' := (H.translate x).out
    have y' := (H.translate y).out
    have h' := (H.translate h).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Ctx.inst, Tm.inst, Ty.inst] at a' p' x' y' h' ⊢
    exact .pairEq a' p' x' y' h'
  | .fstEq e => ⟨.fstEq (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .sndEq e h => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have e' := (H.translate e).out
    have h' := (H.translate h).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Tm.inst, Ty.inst] at e' h' ⊢
    exact .sndEq e' h'
  | .piBeta a b x => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have b' := (H.translate b).out
    have x' := (H.translate x).out
    simp only [Judgment.inst, Ty.replace_sub, Tm.replace_sub, TSub.inst_one, Ctx.inst, Tm.inst] at a' b' x' ⊢
    exact .piBeta a' b' x'
  | .piEta f => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have f' := (H.translate f).out
    simp only [Judgment.inst, Tm.replace_sub, TSub.inst_shift, Tm.inst, Ty.inst] at f' ⊢
    exact .piEta f'
  | .fstBeta a p x y => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have p' := (H.translate p).out
    have x' := (H.translate x).out
    have y' := (H.translate y).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Ctx.inst, Tm.inst] at a' p' x' y' ⊢
    exact .fstBeta a' p' x' y'
  | .sndBeta a p x y h => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have p' := (H.translate p).out
    have x' := (H.translate x).out
    have y' := (H.translate y).out
    have h' := (H.translate h).out
    simp only [Judgment.inst, Ty.replace_sub, TSub.inst_one, Ctx.inst, Tm.inst] at a' p' x' y' h' ⊢
    exact .sndBeta a' p' x' y' h'
  | .sigmaEta w => ⟨.sigmaEta (H.translate w).out,
      fun _ eq => nomatch eq⟩
  | .unit w => ⟨.unit (H.translate w).out,
      fun _ eq => nomatch eq⟩
  | .idElim r x d => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have r' := (H.translate r).out
    have x' := (H.translate x).out
    have d' := (H.translate d).out
    simp only [Judgment.inst, Ty.inst_jType, Ty.inst_atPath, Tm.inst] at r' x' d' ⊢
    exact .idElim r' x' d'
  | .jBeta r x d => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have r' := (H.translate r).out
    have x' := (H.translate x).out
    have d' := (H.translate d).out
    simp only [Judgment.inst, Ty.inst_jType, Ty.inst_atPath, Tm.inst] at r' x' d' ⊢
    exact .jBeta r' x' d'
  | .jEq r e x f d => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have r' := (H.translate r).out
    have e' := (H.translate e).out
    have x' := (H.translate x).out
    have f' := (H.translate f).out
    have d' := (H.translate d).out
    simp only [Judgment.inst, Ty.inst_jType, Ty.inst_atPath, Tm.inst] at r' e' x' f' d' ⊢
    exact .jEq r' e' x' f' d'
  | .introId x => ⟨.introId (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .conv x e => ⟨.conv (H.translate x).out (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .tyRefl x => ⟨.tyRefl (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .tySym e => ⟨.tySym (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .tyTrans e g => ⟨.tyTrans (H.translate e).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .pathEq e f g => ⟨.pathEq (H.translate e).out (H.translate f).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .refl x => ⟨.refl (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .sym e => ⟨.sym (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .trans e g => ⟨.trans (H.translate e).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .eqConv e h => ⟨.eqConv (H.translate e).out (H.translate h).out,
      fun _ eq => nomatch eq⟩
  | .abort u x => ⟨.abort u (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .abortEq u x => ⟨.abortEq u (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .glue u c x y e => ⟨.glue u (H.translate c).out (H.translate x).out (H.translate y).out (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .betaL v u c x y e => ⟨.betaL v u (H.translate c).out (H.translate x).out (H.translate y).out (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .betaR v u c x y e => ⟨.betaR v u (H.translate c).out (H.translate x).out (H.translate y).out (H.translate e).out,
      fun _ eq => nomatch eq⟩
  | .eta u x => ⟨.eta u (H.translate x).out,
      fun _ eq => nomatch eq⟩
  | .glueEq u c x y e g => ⟨.glueEq u (H.translate c).out (H.translate x).out (H.translate y).out (H.translate e).out (H.translate g).out,
      fun _ eq => nomatch eq⟩
  | .extF j w c a => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    have c' := (H.translate c).out
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ctx.inst_ps, Ty.inst] at w' c' a' ⊢
    exact .extF j w' c' a'
  | .extIntro j w c a b r => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    have c' := (H.translate c).out
    have a' := (H.translate a).out
    have b' := (H.translate b).out
    have r' := (H.translate r).out
    simp only [Judgment.inst, Ctx.inst_ps, Tm.inst, Ty.inst] at w' c' a' b' r' ⊢
    exact .extIntro j w' c' a' b' r'
  | .extEq j w c a => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    have c' := (H.translate c).out
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ctx.inst_ps, Ty.inst] at w' c' a' ⊢
    exact .extEq j w' c' a'
  | .extLamEq j w c a b r => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    have c' := (H.translate c).out
    have a' := (H.translate a).out
    have b' := (H.translate b).out
    have r' := (H.translate r).out
    simp only [Judgment.inst, Ctx.inst_ps, Tm.inst, Ty.inst] at w' c' a' b' r' ⊢
    exact .extLamEq j w' c' a' b' r'
  | .extBeta j w c a b r hs u => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have w' := (H.translate w).out
    have c' := (H.translate c).out
    have a' := (H.translate a).out
    have b' := (H.translate b).out
    have r' := (H.translate r).out
    simp only [Judgment.inst, Ctx.inst_ps, Ty.inst_ps, Tm.inst_ps, Tm.inst] at w' c' a' b' r' ⊢
    exact .extBeta j w' c' a' b' r' hs u
  | .evalAt a hs u c => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have c' := (H.translate c).out
    simp only [Judgment.inst, Ty.inst_ps, Tm.inst, Ty.inst] at a' c' ⊢
    exact .evalAt a' hs u c'
  | .boundary a hs u => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ty.inst_ps, Tm.inst_ps, Tm.inst, Ty.inst] at a' ⊢
    exact .boundary a' hs u
  | .evalEq a hs u => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ty.inst_ps, Tm.inst, Ty.inst] at a' ⊢
    exact .evalEq a' hs u
  | .extEta a => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    simp only [Judgment.inst, Tm.inst_ps, Tm.inst, Ty.inst] at a' ⊢
    exact .extEta a'
  | .point hs ht e a => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ctx.inst_ps, Ty.inst_ps, Tm.inst_ps] at a' ⊢
    exact .point hs ht e a'
  | .pointOn hs ht u v e a => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    simp only [Judgment.inst, Ctx.inst_ps, Ty.inst_ps, Tm.inst_ps] at a' ⊢
    exact .pointOn hs ht u v e a'
  | .star a tail e => by
    refine ⟨?_, fun _ eq => nomatch eq⟩
    have a' := (H.translate a).out
    have e' := (H.translate e).out
    have tail' := tail.inst θ
    simp only [Judgment.inst, Ty.replace_sub, Tm.replace_sub, TSub.inst_one, Ctx.inst] at a' e' tail' ⊢
    exact .star a' tail' e'

def Typed.map (h : Typed T E θ) {n m} {B : Base T n} {Γ : Ctx S n m}
    {z : Judgment S n m} (d : Derivation B Γ z) :
    Derivation (B.retarget E) (Γ.inst θ) (z.inst θ) :=
  (h.translate d).out

end RSTT.Ordinary.Replacement
