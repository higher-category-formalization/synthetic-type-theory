import FlatParameters.StartResult
import FlatParameters.HornFactor
import FlatParameters.ArrowLines

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def take (a : Form) := lam (TT.dsections a) (TT.localEdge a)
def P := take A 4
def Q := take B 4
def prepared := all (TT.dsections A) fun v =>
  arr (app (take A) v) (app (take B) (Action.post F v))
def baseData := [preservation,transformations,edge,edge]
def entry (b f z : Form) :=
  let x := fst (fst z)
  let g := fst (snd (fst z))
  let e := snd (snd (fst z))
  let y := Action.post f x
  let j := lam I fun i => app (app f hi) (app g i)
  let w := pair (ShortEdges.actual.rest b y) j (binary .ap (app f hi) e)
  pair (ShortEdges.pairing b) y w
def along (a b f h : Form) := lam (TransportHorn.marked a) fun z =>
  pair (TransportHorn.marked b) (entry b f z) (app (app h (fst (fst z))) (snd z))
def source := TransportHorn.marked A 4
def target := TransportHorn.marked B 4
def act := along A B F H 4
def atOne := invertible (app A hi 4) (app B hi 4) (app F hi 4)
def out := invertible source target act
def desired := onArrow.fn (atOne.fn out)
def z := free 4
def alt := source :: baseData
def witness := app (app H (fst (fst z))) (snd z)
def mem := TT.localEdge B (Action.post F (fst (fst z)))
def needed := TT.localEdge B (fst (entry B F z))

theorem prepTyped (Γ : Env) : Judges (context Γ) (prepared 4) (.univ 0) :=
  ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
theorem hTyped (Γ : Env) : Judges (context Γ) (H 4) (prepared 4) := by
  have k := Judges.here (Γ:=maps Γ) (a:=preservation)
  exact k.conv (prepTyped Γ) (.bind (.refl _) (.bind (Conv.symm .beta) (Conv.symm .beta)))
theorem sourceTyped (Γ : Env) : Judges (context Γ) source (.univ 0) :=
  (((TransportHorn.seenTyped Γ).wk edge).wk transformations).wk preservation
theorem targetTyped (Γ : Env) : Judges (context Γ) target (.univ 0) :=
  ((TransportHorn.seenTyped (Γ.bind edge)).wk transformations).wk preservation
theorem actTyped (Γ : Env) : Judges (context Γ) act (source.fn target) := by
  have l : Extends ((context Γ).bind source) alt := Extends.bind (legal Γ) _
  have x : Judges ((context Γ).bind source) (entry B F z 5) (ShortEdges.pairing B 5) :=
    ofOld (g:=alt) (TT.checked 130 (by decide +kernel)) l
  have d : Judges ((context Γ).bind source) (witness 5) (mem 5) :=
    ofOld (g:=alt) (TT.checked 130 (by decide +kernel)) l
  have k : Judges ((context Γ).bind source) (needed 5) (.univ 0) :=
    ofOld (g:=alt) (TT.checked 130 (by decide +kernel)) l
  have r : Conv (app (take B) (fst (entry B F z)) 5) (app (take B) (Action.post F (fst (fst z))) 5) :=
    .two (.refl _) .fst
  have w : Conv (needed 5) (mem 5) := .trans (Conv.symm .beta) (.trans r .beta)
  exact .lam (sourceTyped Γ) (.pack ((targetTyped Γ).wk source) x (d.conv k w.symm))
theorem atOneTyped (Γ : Env) : Judges (context Γ) atOne (.univ 0) :=
  ofOld (g:=baseData) (TT.checked 100 (by decide +kernel)) (legal Γ)
theorem outTyped (Γ : Env) : Judges (context Γ) out (.univ 0) :=
  invertibleTyped (sourceTyped Γ) (targetTyped Γ) (actTyped Γ)
theorem markedTyped (Γ : Env) : Judges (context Γ) onArrow (.univ 0) :=
  invertibleTyped (uTyped Γ) (vTyped Γ) (fTyped Γ)

end RSTT.FlatParameters.ShortAction
