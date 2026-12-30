import UniverseExtension.SmallPath
import UniverseExtension.SmallPi
import UniverseExtension.Canonical

/-!
Use a single generic display for every small type. Each operation first
classifies the *entire* split display over its parameters. Substitution
then acts exclusively on names. At the original ambient display there is
a comparison with inverses on terms, not an equality of local universes.
-/
namespace RSTT.Simplicial.UniverseExtension.Codes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
set_option maxHeartbeats 300000
abbrev U := Tests.codes.{u} horns
abbrev d := Tests.family.{u} horns
abbrev Code (X : Double.{u+1}) := Hom X U.{u}
abbrev Term {X : Double.{u+1}} (a : Code X) := Sec d a
abbrev Extend {X : Double.{u+1}} (a : Code X) := Sec.context d a

variable {X W E B : Double.{u+1}} {p : Hom E B}
def display : Display admissible.{u+1} := ⟨_,_,d,genericReedy⟩
def el (a : Code X) : TypeOver X := ⟨display,a⟩

theorem el_pull (a : Code X) (g : Hom W X) : el (a.comp g) = (el a).pull g := rfl

def classify (S : Presentation.{u} p) (hp : Fib p) : Classification p d :=
  horns.classify S ((horns_iff _).mpr ((hornTest _).mpr hp))

/-- Keep the dependent indices abstract while transporting a term equation
through the classifier. The two parameter names need not be definitionally equal. -/
theorem natural (F : Classification p d) {a : Hom X B} {b : Hom W B}
    {s : Sec p a} {t : Sec p b} {g : Hom W X} (h : t.map = s.map.comp g) :
    (F.encode t).map = (F.encode s).map.comp g :=
  congrArg F.tag.comp h

def unitSlots : Presentation.{u} (Hom.id Split.terminal.{u+1}) where
  Slot _ := PUnit
  read x _ := x
  over _ _ := rfl
  write _ _ _ := .unit
  read_write _ _ h := h.symm
  inj := by intro _ _ _ x y _; cases x; cases y; rfl

def unitClass : Classification (Hom.id Split.terminal.{u+1}) d :=
  classify unitSlots (TypeOver.unit Split.terminal.{u+1}).d.ok

def piClass : Classification (function d.{u} d) d :=
  classify (Small.pi horns.smallFamily horns.smallFamily) (function_fib genericReedy genericReedy)

def sigmaClass : Classification (sum d.{u} d) d :=
  classify (Small.sigma horns.smallFamily horns.smallFamily) (sum_fib genericReedy genericReedy)

def idClass : Classification (Vertical.paths d.{u}).q d :=
  classify (Vertical.small horns.smallFamily) (Vertical.valid genericReedy).endpoints

variable {I : Cube sig} {D F : Shape I}

def extClass (i : Shape.Inclusion theory D F) :
    Closure (horizontal (inclusion i)) d.{u} d :=
  classify (horns.smallFamily.extension _) (shape_fibration i _ genericReedy)

variable {a : Code X} {b : Code (Extend a)}

def unit (X : Double.{u+1}) : Code X := unitClass.name.comp (Split.forget X)
def pi (b : Code (Extend a)) : Code X := piClass.name.comp (encode b).map
def sigma (b : Code (Extend a)) : Code X := sigmaClass.name.comp (encode b).map
def identity (s t : Term a) : Code X := idClass.name.comp (Split.endpoints s t)

theorem unit_pull (g : Hom W X) : unit W = (unit X).comp g := rfl

theorem pi_pull (b : Code (Extend a)) (g : Hom W X) :
    pi (a := a.comp g) (b.comp (lift d a g)) = (pi b).comp g :=
  congrArg piClass.name.comp (name_pull b g)

theorem sigma_pull (b : Code (Extend a)) (g : Hom W X) :
    sigma (a := a.comp g) (b.comp (lift d a g)) = (sigma b).comp g :=
  congrArg sigmaClass.name.comp (name_pull b g)

theorem identity_pull (s t : Term a) (g : Hom W X) :
    identity (s.pull g) (t.pull g) = (identity s t).comp g := rfl

def star (X : Double.{u+1}) : Term (unit X) :=
  unitClass.encode (TypeOver.star X)

def lam (s : Term b) : Term (pi b) := piClass.encode (Split.lam s)
def applyAt (t : Term (pi b)) : Term b := Split.applyAt b (piClass.decode t)

theorem pi_beta (s : Term b) : applyAt (lam s) = s := by
  unfold applyAt lam
  rw [Classification.beta,piBeta]

theorem pi_eta (t : Term (pi b)) : lam (applyAt t) = t := by
  unfold applyAt lam
  rw [piEta]
  exact piClass.eta _

theorem lam_pull (s : Term b) (g : Hom W X) :
    (lam (a := a.comp g) (s.pull (lift d a g))).map = (lam s).map.comp g :=
  natural piClass (lam_natural s g)

def tuple (x : Term a) (y : Term (b.comp (graph x))) : Term (sigma b) :=
  sigmaClass.encode (Split.tuple x y)

def first (z : Term (sigma b)) : Term a := Split.first (sigmaClass.decode z)
def second (z : Term (sigma b)) : Term (b.comp (graph (first z))) :=
  Split.second (sigmaClass.decode z)

theorem unpack_tuple (x : Term a) (y : Term (b.comp (graph x))) :
    sigmaClass.decode (tuple x y) = Split.tuple x y :=
  sigmaClass.beta _

theorem sigma_fst (x : Term a) (y : Term (b.comp (graph x))) : first (tuple x y) = x := by
  unfold first
  rw [unpack_tuple,first_tuple]

theorem sigma_snd (x : Term a) (y : Term (b.comp (graph x))) :
    (second (tuple x y)).map = y.map := by
  unfold second
  exact congrArg (fun z => (Split.second (b := b) z).map) (unpack_tuple x y)

theorem sigma_eta (z : Term (sigma b)) : tuple (first z) (second z) = z := by
  unfold tuple first second
  rw [sumEta]
  exact sigmaClass.eta _

theorem tuple_pull (x : Term a) (y : Term (b.comp (graph x))) (g : Hom W X) :
    (tuple (b := b.comp (lift d a g)) (x.pull g) (y.pull g)).map = (tuple x y).map.comp g :=
  natural sigmaClass (tuple_natural x y g)

section
variable (i : Shape.Inclusion theory D F) {z : Code (prod X (horiz (shape F)))}
  (s : Term (z.comp (base X (horizontal (inclusion i)))))

def extension : Code X :=
  (extClass i).name.comp (Extension.name (i := horizontal (inclusion i)) (a := z) s)

theorem extension_pull (g : Hom W X) :
    extension i (z := z.comp (over g _)) (s.pull (over g _)) = (extension i s).comp g :=
  congrArg (extClass i).name.comp (Extension.name_pull s g)

theorem ext_beta (x : Extension.Body (i := horizontal (inclusion i)) (a := z) s) :
    (extClass i).openTerm ((extClass i).pack x) = x :=
  (extClass i).beta _

theorem ext_eta (x : Term (extension i s)) :
    (extClass i).pack ((extClass i).openTerm (a := z) (b := s) x) = x :=
  (extClass i).eta _

end
end RSTT.Simplicial.UniverseExtension.Codes
