import ReedyModal

/-! Modal products with an annotated variable. The domain of the
product has a Kan fibration in each degree. No matching condition on
that domain enters the proof. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

variable {B E X Y V : Double.{u}} {p : Hom E B}

/-- Frobenius for an objectwise fibrant domain. -/
theorem dependent_objectwise {q : Hom Y E} (hp : Objectwise p) (hq : Fib q) :
    Fib (dependent p q) := by
  obtain ⟨M, c⟩ := compatible.{u}
  let _ := M
  apply (c.fib _).mp
  rw [fibration_iff, ← trivialCofibrations_rlp]
  apply fromTests
  intro W T i hi
  apply transpose_lifts
  intro a
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).mp hi
  have hm : Mono (map i) := by
    rwa [cofibration_iff, c.cof] at hc
  have : Cofibration (map (lift p a i)) := by
    rw [cofibration_iff,c.cof]
    exact (cartesian p a i).mono_fst_of_mono
  have : WeakEquivalence (map (lift p a i)) := by
    rw [weakEquivalence_iff, c.weak] at hw ⊢
    exact proper a i hp hw
  have : Fibration (map q) := (c.fib _).mpr hq
  exact (lifting _ _).mpr inferInstance

theorem function_objectwise {q : Hom Y V} (hp : Objectwise p) (hq : Fib q) :
    Fib (function p q) :=
  dependent_objectwise (object_pull hp _) (pull_fibration _ _ hq)

open Lock Rules OpenCodes.Geometry

def flatPi (A : Ty (Q X)) (C : Ty (domain A)) : Ty X :=
  ⟨⟨_,_,function (flatMap A.d.p) C.d.p,
    function_objectwise (flat_fib A.d.ok) C.d.ok⟩,(encode C.name).map⟩

variable (A : Ty (Q X)) (C : Ty (domain A))

def abstractFlat (b : C.Value) : (flatPi A C).Value := lam b

def openFlat (f : (flatPi A C).Value) : C.Value :=
  applyAt C.name f

def applyFlat (f : (flatPi A C).Value) (x : A.Value) :
    (C.pull (graph (annotate x))).Value :=
  (openFlat A C f).pull (graph (annotate x))

theorem flat_beta (b : C.Value) (x : A.Value) :
    applyFlat A C (abstractFlat A C b) x = b.pull (graph (annotate x)) :=
  congrArg (fun t : C.Value => t.pull (graph (annotate x))) (piBeta b)

theorem flat_eta (f : (flatPi A C).Value) :
    abstractFlat A C (openFlat A C f) = f := piEta f

def liftAlong {a : Hom X B} {b : Hom Y B} (p : Hom E B) (g : Hom Y X) (e : b = a.comp g) :
    Hom (Sec.context p b) (Sec.context p a) :=
  Sec.extend (g.comp (Sec.drop p b)) ⟨(Sec.var p b).map,
    (Sec.var p b).lies.trans (congrArg (fun t => Hom.comp t (Sec.drop p b)) e)⟩

theorem pullAlong {a : Hom X B} {b : Hom Y B} (p : Hom E B) (g : Hom Y X) (e : b = a.comp g)
    (c : Hom (Sec.context p a) V) :
    (encode (c.comp (liftAlong p g e))).map = (encode c).map.comp g := by
  subst b; exact name_pull c g

def lifted (g : Hom Y X) : Hom (domain (A.pull (action g))) (domain A) :=
  liftAlong (flatMap A.d.p) g (ascend_pull A.name g)

theorem flatPi_pull (g : Hom Y X) :
    flatPi (A.pull (action g)) (C.pull (lifted A g)) = (flatPi A C).pull g := by
  apply congrArg (Family.mk (flatPi A C).d)
  exact pullAlong _ g (ascend_pull A.name g) C.name

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
