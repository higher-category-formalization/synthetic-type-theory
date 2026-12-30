import OpenReedy.Change
import OpenReedy.FaceRules
import OpenReedy.OrdinaryRules

/-!
# Relative soundness over open simplicial contexts

The table has one split family on the telescope of each declaration.
There is no hypothesis on the existence of readings for the derivation,
its subderivations or the conversion rules.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option maxHeartbeats 3500000 in
theorem sound (valid : (language L).Valid) (ok : Admissible (@t)) {z : Judgment sig n m}
    (d : Derivation D Γ z) : Result (@t) D Γ z := by
  induction d with
  | nil => exact ⟨⟨_,_,.nil⟩,fun _ => trivial⟩
  | snoc w _ u v =>
    obtain ⟨X,e,h⟩ := u.1
    obtain ⟨T,f⟩ := v.2 (h.legal w.wf)
    exact ⟨⟨_,_,h.snoc f⟩,fun _ => trivial⟩
  | unitF _ u => exact ⟨u.1,fun _ => ⟨_,.unit⟩⟩
  | var _ i u => exact ⟨u.1,fun h => Reads.ofEval (h i) (.var _ _)⟩
  | unit _ u => exact ⟨u.1,fun _ => ⟨_,.unit,_,.unit _⟩⟩
  | symbolF a w p d u b => exact Result.symbolF ok a w p d u b
  | symbolEq a x y q d u v b => exact Result.symbolEq ok (valid.lookup a).wf a x y q d u v b
  | conv x _ u v =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,g⟩ := v.2 h
    exact ⟨_,g,Reads.atName (u.2 h) x.regular.ctx.wf x.regular.out f⟩
  | tyRefl _ u =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f⟩ := u.2 h
    exact ⟨_,f,f⟩
  | tySym _ u =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,g⟩ := u.2 h
    exact ⟨_,g,f⟩
  | tyTrans p _ u v =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,g⟩ := u.2 h
    obtain ⟨Z,j,k⟩ := v.2 h
    cases g.agree j p.regular.ctx.wf p.regular.out.2
    exact ⟨_,f,k⟩
  | refl _ u =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,s,x⟩ := u.2 h
    exact ⟨_,f,_,x,x⟩
  | sym _ u =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,s,x,y⟩ := u.2 h
    exact ⟨_,f,_,y,x⟩
  | trans p _ u v =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,s,x,y⟩ := u.2 h
    obtain ⟨r,i,j⟩ := Agrees.atName (v.2 h) p.regular.ctx.wf p.regular.out.1 f
    cases y.values i p.regular.ctx.wf p.regular.out.2.2
    exact ⟨_,f,_,x,j⟩
  | eqConv p _ u v =>
    refine ⟨u.1,?_⟩
    intro X e h
    obtain ⟨T,f,g⟩ := v.2 h
    exact ⟨_,g,Agrees.atName (u.2 h) p.regular.ctx.wf p.regular.out.1 f⟩
  | point hs ht p a u => exact Result.points (.whole hs ht p) a u
  | pointOn hs ht f g p a u => exact Result.points (.onShape hs ht f g p) a u
  | star x o y u v => exact Result.star x o y u v
  | pathF a b c u v w => exact Result.pathF a b c u v w
  | piF a b u v => exact Result.piF a b u v
  | sigmaF a b u v => exact Result.sigmaF a b u v
  | idElim a b c u v w => exact Result.idElim a b c u v w
  | jBeta a b c u v w => exact Result.jBeta a b c u v w
  | jEq a b c d e u v w x y => exact Result.jEq a b c d e u v w x y
  | introId a u => exact Result.introId a u
  | lam a b u v => exact Result.lam a b u v
  | app a b u v => exact Result.app a b u v
  | pair a b c d u v w x => exact Result.pair a b c d u v w x
  | fst a u => exact Result.fst a u
  | snd a u => exact Result.snd a u
  | pathEq a b c u v w => exact Result.pathEq a b c u v w
  | piEq a b c u v w => exact Result.piEq a b c u v w
  | sigmaEq a b c u v w => exact Result.sigmaEq a b c u v w
  | reflEq a u => exact Result.reflEq a u
  | lamEq a b u v => exact Result.lamEq a b u v
  | appEq a b c u v w => exact Result.appEq a b c u v w
  | pairEq a b c d e u v w x y => exact Result.pairEq a b c d e u v w x y
  | fstEq a u => exact Result.fstEq a u
  | sndEq a b u v => exact Result.sndEq a b u v
  | piBeta a b c u v w => exact Result.piBeta a b c u v w
  | piEta a u => exact Result.piEta a u
  | fstBeta a b c d u v w x => exact Result.fstBeta a b c d u v w x
  | sndBeta a b c d e u v w x y => exact Result.sndBeta a b c d e u v w x y
  | sigmaEta a u => exact Result.sigmaEta a u
  | abort a b u => exact Result.abort a b u
  | abortEq a b u => exact Result.abortEq a b u
  | glue a b c d e u v w x => exact Result.glue a b c d e u v w x
  | betaL a b c d e f u v w x => exact Result.betaL a b c d e f u v w x
  | betaR a b c d e f u v w x => exact Result.betaR a b c d e f u v w x
  | eta a b u => exact Result.eta a b u
  | glueEq a b c d e f u v w x y => exact Result.glueEq a b c d e f u v w x y
  | extF a b c d u v w => exact Result.extF a b c d u v w
  | extIntro a b c d e f u v w x y => exact Result.extIntro a b c d e f u v w x y
  | evalAt a b c d u v => exact Result.evalAt a b c d u v
  | boundary a b c u => exact Result.boundary a b c u
  | extBeta a b c d e f g h u v w x y => exact Result.extBeta a b c d e f g h u v w x y
  | extEta a u => exact Result.extEta a u
  | extEq a b c d u v w => exact Result.extEq a b c d u v w
  | extLamEq a b c d e f u v w x y => exact Result.extLamEq a b c d e f u v w x y
  | evalEq a b c u => exact Result.evalEq a b c u

theorem openType (valid : (language L).Valid) (ok : Admissible (@t))
    (d : IsType D Γ A) {e : Env (stage D) m X} (h : Legal (@t) Γ e) :
    ∃! T, Named (@t) e A T := by
  obtain ⟨T,p⟩ := (sound valid ok d).2 h
  exact ⟨_,p,fun _ q => q.agree p d.regular.ctx.wf d⟩

theorem openTerm (valid : (language L).Valid) (ok : Admissible (@t))
    (d : HasType D Γ a A) {e : Env (stage D) m X} (h : Legal (@t) Γ e) :
    ∃! v : Elem X, Named (@t) e A v.type ∧ Eval (@t) e a v := by
  obtain ⟨T,f,s,x⟩ := (sound valid ok d).2 h
  exact ⟨_,⟨f.atElem s,x⟩,fun _ y => y.2.agree x d.regular.ctx.wf
    (y.1.agree (f.atElem s) d.regular.ctx.wf d.regular.out) d⟩

end
end RSTT.Simplicial.Split.Open
