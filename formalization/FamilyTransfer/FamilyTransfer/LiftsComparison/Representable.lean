import FamilyTransfer.Lifts.Yoneda
import FamilyTransfer.LiftsComparison.Elements
import FamilyTransfer.NerveYoneda.Yoneda

/-!
# Comparing two realizations of the representable

One display is the fiber of source evaluation on the exponential.
The other consists of composable strings with a chosen incoming arrow
at the first vertex. Agreement at the identity determines endomorphisms
of either display.
-/
namespace RSTT.Simplicial.Families.LiftComparison
open Transfer Transfer.Double Transfer.Geometric Transfer.NerveYoneda Covariant
universe a e w u v r s

variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x}

namespace Representable
open Based
variable {C : Cat.{u,v}} {j : C.Obj} {b : Hom W C.object}

abbrev pointAt (j : C.Obj) := constant one j

def incoming (j : C.Obj) : Sec (represent j).π (pointAt j) :=
  atElement (F := represent j) one (Between.id j)

def fromElements (j : C.Obj) : Sec (π (pointAt j)) (represent j).π :=
  classify (cone j)

def toElements (j : C.Obj) : Sec (represent j).π (π (pointAt j)) :=
  Covariant.Yoneda.extend (Elements.witness _) (incoming j)

theorem source (j : C.Obj) :
    (fromElements j).map.comp (origin j) = (identity (pointAt j)).map := by
  apply line_ext
  exact (congrArg (fun k => Hom.comp k (over (origin j) intervalObject))
    (congrArg Directed.run (read_classify (a := pointAt j) (cone j)))).trans
    ((cone_fixed j).trans (identity_line _).symm)

theorem target (j : C.Obj) :
    (toElements j).map.comp (identity (pointAt j)).map = origin j :=
  congrArg Sec.map (Covariant.Yoneda.evaluate_extend (Elements.witness _) (incoming j))

variable {X Y Z : Double} {h : Hom X C.object} {k : Hom Y C.object} {l : Hom Z C.object}

def seq (u : Sec k h) (v : Sec l k) : Sec l h :=
  ⟨v.map.comp u.map, (congrArg (fun g => Hom.comp g u.map) v.lies).trans u.lies⟩

theorem left (j : C.Obj) :
    (fromElements j).map.comp (toElements j).map = .id _ := by
  let a := pointAt j
  let q := seq (toElements j) (fromElements j)
  let u : Sec (π a) (π a) := ⟨.id _,rfl⟩
  have e : Covariant.Yoneda.evaluate q = Covariant.Yoneda.evaluate u :=
    Sec.ext ((congrArg (fromElements j).map.comp (target j)).trans (source j))
  exact congrArg Sec.map (Covariant.Yoneda.unique (Based.strict C.rs55Inverse _) e)

theorem right (j : C.Obj) :
    (toElements j).map.comp (fromElements j).map = .id _ := by
  let q := seq (fromElements j) (toElements j)
  let u : Sec (represent j).π (represent j).π := ⟨.id _,rfl⟩
  have e : NerveYoneda.Yoneda.restrict q = NerveYoneda.Yoneda.restrict u :=
    Sec.ext ((congrArg (toElements j).map.comp (source j)).trans (target j))
  have h := (NerveYoneda.Yoneda.extend_restrict q).symm.trans
    ((congrArg NerveYoneda.Yoneda.extend e).trans (NerveYoneda.Yoneda.extend_restrict u))
  exact congrArg Sec.map h

def compare (j : C.Obj) : Comparison (π (pointAt j)) (represent j).π where
  source := ⟨(toElements j).map, (fromElements j).map, Hom.at (left j), Hom.at (right j)⟩
  target := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  comm z := (Hom.at (toElements j).lies z).symm

def arrows (s : Sec (represent j).π b) :
    Directed.Arrows ((pointAt j).comp (unique W)) b := asTerm (seq s (fromElements j))

def elements (t : Directed.Arrows ((pointAt j).comp (unique W)) b) :
    Sec (represent j).π b := seq (ofTerm t) (toElements j)

theorem arrows_elements (t : Directed.Arrows ((pointAt j).comp (unique W)) b) :
    arrows (elements t) = t := by
  have h : seq (elements t) (fromElements j) = ofTerm t :=
    Sec.ext (congrArg (fun k => Hom.comp k (ofTerm t).map) (left j))
  exact (congrArg asTerm h).trans (term_roundtrip t)

theorem elements_arrows (s : Sec (represent j).π b) : elements (arrows s) = s := by
  unfold elements arrows
  rw [section_roundtrip]
  exact Sec.ext (congrArg (fun k => Hom.comp k s.map) (right j))

theorem cone_run (s : Sec (represent j).π b) :
    (Directed.ofTerm (arrows s)).run = (cone j).run.comp (over s.map intervalObject) := by
  unfold arrows asTerm
  rw [Directed.ofTerm_term]
  exact congrArg (fun k => Hom.comp k (over s.map intervalObject))
    (congrArg Directed.run (read_classify (a := pointAt j) (cone j)))

theorem first_vertex (s : Sec (represent j).π b) {m n} (z : W.level m n) :
    (Cylinder.vertical (Directed.ofTerm (arrows s)).run z (constAt 1) 0).mor =
      Between.mor (Family.value s z) := by
  change Cylinder.upright (Directed.ofTerm (arrows s)).run z (constAt 1) 0 = _
  rw [cone_run]
  have e : Cylinder.upright ((cone j).run.comp (over s.map intervalObject)) z (constAt 1) 0 =
      Cylinder.upright (cone j).run (s.map.app z) (constAt 1) 0 := by
    unfold Cylinder.upright Cylinder.segment
    exact congrArg (fun y : C.String 1 => y.mor 0 1 (by decide))
      (congrArg (cone j).run.app (Prod.ext (s.map.nat _ _ z) rfl))
  exact e.trans ((cone_first j _).trans
    (congrArg (fun q : (represent j).String m => Between.mor q.2) (Family.unpack s z)))

end Representable
end RSTT.Simplicial.Families.LiftComparison
