import ModalSTT.Variables

/-! A resolved display interprets the type former. The domain of modal
abstraction is the annotated extension, before fibrant replacement. -/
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

namespace World
open Lock Rules OpenCodes.Geometry

variable (G : World.{u}) (A : Fam G.lock)

def boxTy : Fam G :=
  let R := correction A.d
  ⟨⟨_,_,R.drop,R.fib⟩, G.name A.name⟩

def promote (x : Val A) : Val (boxTy G A) :=
  let R := correction A.d
  ⟨R.unit.comp (G.name x.map), by
    refine (congrArg (fun h => Hom.comp h (G.name x.map)) R.triangle).trans ?_
    exact congrArg (G.name (B := A.d.V)) x.lies⟩

def includeAt : Arr (G.scope A) (G.extend (G.boxTy A)) :=
  (plain A.d).toIntroduction.introAt (G.name A.name)

def includeLocked : Arr (G.scope A) (G.scope (G.lock.boxTy A)) :=
  (locked A.d).toIntroduction.introAt (G.name A.name)

def recBox (C : Fam (G.extend (G.boxTy A))) (v : Val (C.pull (G.includeAt A))) : Val C :=
  Introduction.eliminate (choose (plain A.d) C.d) (a := G.name A.name) (b := C.name) v

def recLocked (C : Fam (G.scope (G.lock.boxTy A))) (v : Val (C.pull (G.includeLocked A))) :
    Val C :=
  Introduction.eliminate (R := (locked A.d).toIntroduction) (choose (locked A.d) C.d) (a := G.name A.name) (b := C.name) v

theorem recBox_beta (C : Fam (G.extend (G.boxTy A))) (v : Val (C.pull (G.includeAt A))) :
    (G.recBox A C v).pull (G.includeAt A) = v :=
  Introduction.beta (choose (plain A.d) C.d) (a := G.name A.name) (b := C.name) v

theorem recLocked_beta (C : Fam (G.scope (G.lock.boxTy A))) (v : Val (C.pull (G.includeLocked A))) :
    (G.recLocked A C v).pull (G.includeLocked A) = v :=
  Introduction.beta (R := (locked A.d).toIntroduction) (choose (locked A.d) C.d) (a := G.name A.name) (b := C.name) v

def product (C : Fam (G.scope A)) : Fam G :=
  ⟨⟨_,_,function (flatMap A.d.p) C.d.p,
    function_objectwise (flat_fib A.d.ok) C.d.ok⟩,(encode C.name).map⟩

variable {G} {D : World.{u}}

def raise (g : Arr G D) (T : Fam D) : Arr (G.extend (T.pull g)) (D.extend T) :=
  lift T.d.p T.name g

def raiseLocked (g : Arr G D) (T : Fam D.lock) :
    Arr (G.scope (T.pull (freeze g))) (D.scope T) :=
  liftAlong (flatMap T.d.p) g (name_pull g T.name)

theorem locked_pull (g : Arr G D) (T : Fam D.lock) (C : Fam (D.scope T)) :
    product G (T.pull (freeze g)) (C.pull (raiseLocked g T)) = (product D T C).pull g :=
  congrArg (Family.mk (product D T C).d) (pullAlong _ g (name_pull g T.name) C.name)

theorem boxTy_pull (g : Arr G D) (T : Fam D.lock) :
    G.boxTy (T.pull (freeze g)) = (D.boxTy T).pull g :=
  congrArg (Family.mk (D.boxTy T).d) (name_pull g T.name)

theorem promote_pull (g : Arr G D) (T : Fam D.lock) (x : Val T) :
    (G.promote (T.pull (freeze g)) (x.pull (freeze g))).map = ((D.promote T x).pull g).map :=
  congrArg (correction T.d).unit.comp (name_pull g x.map)

variable (G) (T : Fam G) (x : Val T)

def reflexivity : Val (TypeOver.identity T x x) :=
  ⟨(paths T.d).r.comp x.map, congrArg (fun f => Hom.comp f x.map) (paths T.d).factors⟩

def based : World := live ((paths T.d).based x.map)

def center : Arr G (G.based T x) := (paths T.d).reflAt x.map

def pathInd (C : Fam (G.based T x)) (d : Val (C.pull (G.center T x))) : Val C :=
  Paths.eliminate (basedJ T.d C.d) (a := x.map) (b := C.name) d

theorem pathInd_beta (C : Fam (G.based T x)) (d : Val (C.pull (G.center T x))) :
    (G.pathInd T x C d).pull (G.center T x) = d :=
  Paths.beta (basedJ T.d C.d) (a := x.map) (b := C.name) d

def toBased (y : Val T) (p : Val (TypeOver.identity T x y)) : Arr G (G.based T x) :=
  Sec.extend (.id _) ⟨p.map, congrArg (Sec.drop _ _).comp p.lies⟩

def shiftPath {H : World.{u}} (g : Arr H G) :
    Arr (H.based (T.pull g) (x.pull g)) (G.based T x) := lift (paths T.d).source x.map g

theorem pathInd_natural (C : Fam (G.based T x)) (d : Val (C.pull (G.center T x)))
    {H : World.{u}} (g : Arr H G) :
    H.pathInd (T.pull g) (x.pull g) (C.pull (G.shiftPath T x g)) (d.pull g) =
      (G.pathInd T x C d).pull (G.shiftPath T x g) :=
  Paths.natural (basedJ T.d C.d) (a := x.map) (b := C.name) d g

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
