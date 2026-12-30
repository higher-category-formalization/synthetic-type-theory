import ModalSTT.Syntax

/-! Substitution of declarations (including open families) is distinct
from the explicitly typed context substitutions inside the language. -/
namespace RSTT.ModalSTT
variable {th ψ : ModalTheory} {σ τ : Nat → Raw} {j : Fact Raw}

private theorem listCongr {x y : Raw} {l r : List Raw} (e : x = y) (f : l = r) :
    x :: l = y :: r := by rw [e, f]

theorem Raw.substAtom (σ : Nat → Raw) (n) : Raw.subst σ (.atom n) = σ n := rfl

theorem Raw.substId (x : Raw) : Raw.subst Raw.atom x = x :=
  Raw.rec (motive_1 := fun t => Raw.subst Raw.atom t = t)
    (motive_2 := fun xs => xs.map (Raw.subst Raw.atom) = xs)
    (fun _ => rfl)
    (fun o xs ih => (Raw.fold_call _ _ o xs).trans (congrArg (Raw.call o) ih)) rfl
    (fun _ _ hx hs => listCongr hx hs) x

theorem Raw.substComp (σ τ : Nat → Raw) (x : Raw) :
    Raw.subst τ (Raw.subst σ x) = Raw.subst (Raw.subst τ ∘ σ) x := by
  refine Raw.rec (motive_1 := fun t =>
    Raw.subst τ (Raw.subst σ t) = Raw.subst (Raw.subst τ ∘ σ) t)
    (motive_2 := fun xs => (xs.map (Raw.subst σ)).map (Raw.subst τ) =
      xs.map (Raw.subst (Raw.subst τ ∘ σ))) (fun _ => rfl) ?_ rfl
    (fun _ _ hx hs => listCongr hx hs) x
  intro o xs ih
  unfold Raw.subst at *
  rw [Raw.fold_call, Raw.fold_call, Raw.fold_call, ih]

def Interprets (th ψ : ModalTheory) (σ : Nat → Raw) :=
  ∀ j, th j → Derives ψ (j.map (Raw.subst σ))

theorem Derives.instantiate (h : Interprets th ψ σ) (d : Derives th j) :
    Derives ψ (j.map (Raw.subst σ)) := by
  induction d with
| hyp a => exact h _ a
| refl _ => exact .refl _
| symm _ i => exact Derives.symm i
| trans _ _ i k => exact Derives.trans i k
| congr o l r _ i =>
    simp only [Fact.map,Raw.subst,Raw.fold_call,List.map_append,List.map_cons] at *
    exact Derives.congr _ _ _ i
| convC _ _ i k => exact Derives.convC i k
| convS _ _ _ _ i k l m => exact Derives.convS i k l m
| convT _ _ _ i k l => exact Derives.convT i k l
| convM _ _ _ _ i k l m => exact Derives.convM i k l m
| empty => exact Derives.empty
| lock _ i0 => exact Derives.lock i0
| ext _ _ i0 i1 => exact Derives.ext i0 i1
| ann _ _ i0 i1 => exact Derives.ann i0 i1
| id _ i0 => exact Derives.id i0
| terminal _ i0 => exact Derives.terminal i0
| compose _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.compose i0 i1 i2 i3 i4
| under _ _ _ i0 i1 i2 => exact Derives.under i0 i1 i2
| key _ i0 => exact Derives.key i0
| drop _ _ i0 i1 => exact Derives.drop i0 i1
| forget _ _ i0 i1 => exact Derives.forget i0 i1
| pull _ _ _ _ i0 i1 i2 i3 => exact Derives.pull i0 i1 i2 i3
| term _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.term i0 i1 i2 i3 i4
| var _ _ i0 i1 => exact Derives.var i0 i1
| fresh _ _ i0 i1 => exact Derives.fresh i0 i1
| pair _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.pair i0 i1 i2 i3 i4
| bind _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.bind i0 i1 i2 i3 i4
| leftId _ _ _ i0 i1 i2 => exact Derives.leftId i0 i1 i2
| rightId _ _ _ i0 i1 i2 => exact Derives.rightId i0 i1 i2
| assoc _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact Derives.assoc i0 i1 i2 i3 i4 i5 i6
| terminalUnique _ _ i0 i1 => exact Derives.terminalUnique i0 i1
| pullId _ _ i0 i1 => exact Derives.pullId i0 i1
| pullComp _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact Derives.pullComp i0 i1 i2 i3 i4 i5
| termId _ _ _ i0 i1 i2 => exact Derives.termId i0 i1 i2
| termComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact Derives.termComp i0 i1 i2 i3 i4 i5 i6
| lockTwice _ i0 => exact Derives.lockTwice i0
| underId _ i0 => exact Derives.underId i0
| underComp _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.underComp i0 i1 i2 i3 i4
| underTwice _ _ _ i0 i1 i2 => exact Derives.underTwice i0 i1 i2
| keyNatural _ _ _ i0 i1 i2 => exact Derives.keyNatural i0 i1 i2
| keyLocked _ i0 => exact Derives.keyLocked i0
| underKey _ i0 => exact Derives.underKey i0
| dropPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.dropPair i0 i1 i2 i3 i4
| varPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.varPair i0 i1 i2 i3 i4
| etaPair _ _ i0 i1 => exact Derives.etaPair i0 i1
| forgetBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.forgetBind i0 i1 i2 i3 i4
| freshBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.freshBind i0 i1 i2 i3 i4
| etaBind _ _ i0 i1 => exact Derives.etaBind i0 i1
| liftSub _ _ _ _ i0 i1 i2 i3 => exact Derives.liftSub i0 i1 i2 i3
| liftAnn _ _ _ _ i0 i1 i2 i3 => exact Derives.liftAnn i0 i1 i2 i3
| box _ _ i0 i1 => exact Derives.box i0 i1
| introBox _ _ _ i0 i1 i2 => exact Derives.introBox i0 i1 i2
| boxPull _ _ _ _ i0 i1 i2 i3 => exact Derives.boxPull i0 i1 i2 i3
| introPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.introPull i0 i1 i2 i3 i4
| includeAt _ _ i0 i1 => exact Derives.includeAt i0 i1
| recBox _ _ _ _ i0 i1 i2 i3 => exact Derives.recBox i0 i1 i2 i3
| recBoxBeta _ _ _ _ i0 i1 i2 i3 => exact Derives.recBoxBeta i0 i1 i2 i3
| includeLocked _ _ i0 i1 => exact Derives.includeLocked i0 i1
| recLocked _ _ _ _ i0 i1 i2 i3 => exact Derives.recLocked i0 i1 i2 i3
| recLockedBeta _ _ _ _ i0 i1 i2 i3 => exact Derives.recLockedBeta i0 i1 i2 i3
| pi _ _ _ i0 i1 i2 => exact Derives.pi i0 i1 i2
| lam _ _ _ _ i0 i1 i2 i3 => exact Derives.lam i0 i1 i2 i3
| app _ _ _ _ i0 i1 i2 i3 => exact Derives.app i0 i1 i2 i3
| piBeta _ _ _ _ i0 i1 i2 i3 => exact Derives.piBeta i0 i1 i2 i3
| piEta _ _ _ _ i0 i1 i2 i3 => exact Derives.piEta i0 i1 i2 i3
| piPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.piPull i0 i1 i2 i3 i4
| modalPi _ _ _ i0 i1 i2 => exact Derives.modalPi i0 i1 i2
| modalLam _ _ _ _ i0 i1 i2 i3 => exact Derives.modalLam i0 i1 i2 i3
| modalOpen _ _ _ _ i0 i1 i2 i3 => exact Derives.modalOpen i0 i1 i2 i3
| modalPiBeta _ _ _ _ i0 i1 i2 i3 => exact Derives.modalPiBeta i0 i1 i2 i3
| modalPiEta _ _ _ _ i0 i1 i2 i3 => exact Derives.modalPiEta i0 i1 i2 i3
| modalPiPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.modalPiPull i0 i1 i2 i3 i4
| one _ i0 => exact Derives.one i0
| star _ i0 => exact Derives.star i0
| sigma _ _ _ i0 i1 i2 => exact Derives.sigma i0 i1 i2
| graph _ _ _ i0 i1 i2 => exact Derives.graph i0 i1 i2
| pack _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.pack i0 i1 i2 i3 i4
| fst _ _ _ _ i0 i1 i2 i3 => exact Derives.fst i0 i1 i2 i3
| snd _ _ _ _ i0 i1 i2 i3 => exact Derives.snd i0 i1 i2 i3
| fstBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.fstBeta i0 i1 i2 i3 i4
| sndBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.sndBeta i0 i1 i2 i3 i4
| sigmaEta _ _ _ _ i0 i1 i2 i3 => exact Derives.sigmaEta i0 i1 i2 i3
| sigmaPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.sigmaPull i0 i1 i2 i3 i4
| path _ _ _ _ i0 i1 i2 i3 => exact Derives.path i0 i1 i2 i3
| reflAt _ _ _ i0 i1 i2 => exact Derives.reflAt i0 i1 i2
| based _ _ _ i0 i1 i2 => exact Derives.based i0 i1 i2
| center _ _ _ i0 i1 i2 => exact Derives.center i0 i1 i2
| endPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.endPath i0 i1 i2 i3 i4
| centerRefl _ _ _ i0 i1 i2 => exact Derives.centerRefl i0 i1 i2
| indPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.indPath i0 i1 i2 i3 i4
| indBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.indBeta i0 i1 i2 i3 i4
| pathPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact Derives.pathPull i0 i1 i2 i3 i4 i5
| shiftPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact Derives.shiftPath i0 i1 i2 i3 i4
| jPull _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact Derives.jPull i0 i1 i2 i3 i4 i5 i6
| dropInclude _ _ i0 i1 => exact Derives.dropInclude i0 i1
| pairComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact Derives.pairComp i0 i1 i2 i3 i4 i5 i6
| graphPair _ _ _ i0 i1 i2 => exact Derives.graphPair i0 i1 i2
| raiseDrop _ _ _ _ i0 i1 i2 i3 => exact Derives.raiseDrop i0 i1 i2 i3
| raiseForget _ _ _ _ i0 i1 i2 i3 => exact Derives.raiseForget i0 i1 i2 i3
| lamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact Derives.lamPull i0 i1 i2 i3 i4 i5
| modalLamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact Derives.modalLamPull i0 i1 i2 i3 i4 i5
| boxAt _ _ _ i0 i1 i2 => exact Derives.boxAt i0 i1 i2

theorem Derives.cut (h : ∀ j, th j → Derives ψ j) (d : Derives th j) : Derives ψ j := by
  have e (k : Fact Raw) : k.map (Raw.subst Raw.atom) = k := by
    cases k <;> simp only [Fact.map, Raw.substId]
  rw [← e j]
  exact d.instantiate (fun k v => (e k).symm ▸ h k v)

theorem Derives.weaken (h : ∀ j, th j → ψ j) (d : Derives th j) : Derives ψ j :=
  d.cut (fun k v => .hyp (h k v))

end RSTT.ModalSTT
