import TriangulatedModel.StrictBindings
import TriangulatedModel.StrictBoxes
import TriangulatedModel.StrictFamilies
import TriangulatedModel.StrictSubstitution

/-!
# Cubical soundness for every derivation of ModalSTT.Syntax

Only the declared atomic assumptions must hold. Both context
and term equality are interpreted by equality of sorted values.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

def Models (th : ModalTheory) (ρ : Nat → Value.{u}) :=
  ∀ j, th j → Holds (j.map (eval ρ))

theorem sound {th : ModalTheory} {ρ : Nat → Value.{u}} (h : Models th ρ)
    {j} (d : Derives th j) : Holds (j.map (eval ρ)) := by
  induction d with
| hyp v => exact h _ v
| refl x => exact Holds.eq _
| symm _ i => simp only [Fact.map] at *; rw [i.equal]; constructor
| trans _ _ i k => simp only [Fact.map] at *; rw [i.equal,k.equal]; constructor
| congr o l r _ i =>
    simp only [Fact.map,eval,ModalSTT.Raw.fold_call,List.map_append,List.map_cons] at *
    rw [i.equal]; constructor
| convC _ _ i j => simp only [Fact.map] at *; rwa [← j.equal]
| convS _ _ _ _ i j k l => simp only [Fact.map] at *; rwa [← j.equal,← k.equal,← l.equal]
| convT _ _ _ i j k => simp only [Fact.map] at *; rwa [← j.equal,← k.equal]
| convM _ _ _ _ i j k l => simp only [Fact.map] at *; rwa [← j.equal,← k.equal,← l.equal]
| empty => exact check_empty
| lock _ i0 => exact check_lock i0
| ext _ _ i0 i1 => exact check_ext i0 i1
| ann _ _ i0 i1 => exact check_ann i0 i1
| id _ i0 => exact check_id i0
| terminal _ i0 => exact check_terminal i0
| compose _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_compose i0 i1 i2 i3 i4
| under _ _ _ i0 i1 i2 => exact check_under i0 i1 i2
| key _ i0 => exact check_key i0
| drop _ _ i0 i1 => exact check_drop i0 i1
| forget _ _ i0 i1 => exact check_forget i0 i1
| pull _ _ _ _ i0 i1 i2 i3 => exact check_pull i0 i1 i2 i3
| term _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_term i0 i1 i2 i3 i4
| var _ _ i0 i1 => exact check_var i0 i1
| fresh _ _ i0 i1 => exact check_fresh i0 i1
| pair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_pair i0 i1 i2 i3 i4
| bind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_bind i0 i1 i2 i3 i4
| leftId _ _ _ i0 i1 i2 => exact check_leftId i0 i1 i2
| rightId _ _ _ i0 i1 i2 => exact check_rightId i0 i1 i2
| assoc _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_assoc i0 i1 i2 i3 i4 i5 i6
| terminalUnique _ _ i0 i1 => exact check_terminalUnique i0 i1
| pullId _ _ i0 i1 => exact check_pullId i0 i1
| pullComp _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_pullComp i0 i1 i2 i3 i4 i5
| termId _ _ _ i0 i1 i2 => exact check_termId i0 i1 i2
| termComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_termComp i0 i1 i2 i3 i4 i5 i6
| lockTwice _ i0 => exact check_lockTwice i0
| underId _ i0 => exact check_underId i0
| underComp _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_underComp i0 i1 i2 i3 i4
| underTwice _ _ _ i0 i1 i2 => exact check_underTwice i0 i1 i2
| keyNatural _ _ _ i0 i1 i2 => exact check_keyNatural i0 i1 i2
| keyLocked _ i0 => exact check_keyLocked i0
| underKey _ i0 => exact check_underKey i0
| dropPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_dropPair i0 i1 i2 i3 i4
| varPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_varPair i0 i1 i2 i3 i4
| etaPair _ _ i0 i1 => exact check_etaPair i0 i1
| forgetBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_forgetBind i0 i1 i2 i3 i4
| freshBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_freshBind i0 i1 i2 i3 i4
| etaBind _ _ i0 i1 => exact check_etaBind i0 i1
| liftSub _ _ _ _ i0 i1 i2 i3 => exact check_liftSub i0 i1 i2 i3
| liftAnn _ _ _ _ i0 i1 i2 i3 => exact check_liftAnn i0 i1 i2 i3
| box _ _ i0 i1 => exact check_box i0 i1
| introBox _ _ _ i0 i1 i2 => exact check_introBox i0 i1 i2
| boxPull _ _ _ _ i0 i1 i2 i3 => exact check_boxPull i0 i1 i2 i3
| introPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_introPull i0 i1 i2 i3 i4
| includeAt _ _ i0 i1 => exact check_includeAt i0 i1
| recBox _ _ _ _ i0 i1 i2 i3 => exact check_recBox i0 i1 i2 i3
| recBoxBeta _ _ _ _ i0 i1 i2 i3 => exact check_recBoxBeta i0 i1 i2 i3
| includeLocked _ _ i0 i1 => exact check_includeLocked i0 i1
| recLocked _ _ _ _ i0 i1 i2 i3 => exact check_recLocked i0 i1 i2 i3
| recLockedBeta _ _ _ _ i0 i1 i2 i3 => exact check_recLockedBeta i0 i1 i2 i3
| pi _ _ _ i0 i1 i2 => exact check_pi i0 i1 i2
| lam _ _ _ _ i0 i1 i2 i3 => exact check_lam i0 i1 i2 i3
| app _ _ _ _ i0 i1 i2 i3 => exact check_app i0 i1 i2 i3
| piBeta _ _ _ _ i0 i1 i2 i3 => exact check_piBeta i0 i1 i2 i3
| piEta _ _ _ _ i0 i1 i2 i3 => exact check_piEta i0 i1 i2 i3
| piPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_piPull i0 i1 i2 i3 i4
| modalPi _ _ _ i0 i1 i2 => exact check_modalPi i0 i1 i2
| modalLam _ _ _ _ i0 i1 i2 i3 => exact check_modalLam i0 i1 i2 i3
| modalOpen _ _ _ _ i0 i1 i2 i3 => exact check_modalOpen i0 i1 i2 i3
| modalPiBeta _ _ _ _ i0 i1 i2 i3 => exact check_modalPiBeta i0 i1 i2 i3
| modalPiEta _ _ _ _ i0 i1 i2 i3 => exact check_modalPiEta i0 i1 i2 i3
| modalPiPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_modalPiPull i0 i1 i2 i3 i4
| one _ i0 => exact check_one i0
| star _ i0 => exact check_star i0
| sigma _ _ _ i0 i1 i2 => exact check_sigma i0 i1 i2
| graph _ _ _ i0 i1 i2 => exact check_graph i0 i1 i2
| pack _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_pack i0 i1 i2 i3 i4
| fst _ _ _ _ i0 i1 i2 i3 => exact check_fst i0 i1 i2 i3
| snd _ _ _ _ i0 i1 i2 i3 => exact check_snd i0 i1 i2 i3
| fstBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_fstBeta i0 i1 i2 i3 i4
| sndBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_sndBeta i0 i1 i2 i3 i4
| sigmaEta _ _ _ _ i0 i1 i2 i3 => exact check_sigmaEta i0 i1 i2 i3
| sigmaPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_sigmaPull i0 i1 i2 i3 i4
| path _ _ _ _ i0 i1 i2 i3 => exact check_path i0 i1 i2 i3
| reflAt _ _ _ i0 i1 i2 => exact check_reflAt i0 i1 i2
| based _ _ _ i0 i1 i2 => exact check_based i0 i1 i2
| center _ _ _ i0 i1 i2 => exact check_center i0 i1 i2
| endPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_endPath i0 i1 i2 i3 i4
| centerRefl _ _ _ i0 i1 i2 => exact check_centerRefl i0 i1 i2
| indPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_indPath i0 i1 i2 i3 i4
| indBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_indBeta i0 i1 i2 i3 i4
| pathPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_pathPull i0 i1 i2 i3 i4 i5
| shiftPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_shiftPath i0 i1 i2 i3 i4
| jPull _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_jPull i0 i1 i2 i3 i4 i5 i6
| dropInclude _ _ i0 i1 => exact check_dropInclude i0 i1
| pairComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_pairComp i0 i1 i2 i3 i4 i5 i6
| graphPair _ _ _ i0 i1 i2 => exact check_graphPair i0 i1 i2
| raiseDrop _ _ _ _ i0 i1 i2 i3 => exact check_raiseDrop i0 i1 i2 i3
| raiseForget _ _ _ _ i0 i1 i2 i3 => exact check_raiseForget i0 i1 i2 i3
| lamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_lamPull i0 i1 i2 i3 i4 i5
| modalLamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_modalLamPull i0 i1 i2 i3 i4 i5
| boxAt _ _ _ i0 i1 i2 => exact check_boxAt i0 i1 i2

end World
end StrictFlat
end Context
end RSTT.Triangulated
