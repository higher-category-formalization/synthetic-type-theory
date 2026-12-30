import Descent.Formations

/-!
# Incomparable intermediate types in open contexts

All four exceptional comparisons have inhabitants, already for
expressions of result type unit. Each expression also computes to the
same canonical unit term on the two sides.
-/
namespace RSTT.Descent.Examples
open Ordinary
variable {S : Signature} {T : Theory S}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m}

structure Fork (B : Base T n) (Γ : Ctx S n m) (hidden whole : Tm S n m) where
  A : Ty S n m
  C : Ty S n m
  left : HasType B Γ hidden A
  right : HasType B Γ hidden C
  apart : ¬ Nonempty (TyEq B Γ A C)
  first : HasType B Γ whole .unit
  second : HasType B Γ whole .unit
  leftBeta : TmEq B Γ whole .unit .unit
  rightBeta : TmEq B Γ whole .unit .unit

abbrev arr : Ty S n m := .pi .unit .unit
abbrev higher : Ty S n m := .pi arr arr
abbrev ident : Tm S n m := .lam (.var 0)

variable (w : WFContext B Γ)

def arrType : IsType B Γ arr := .piF (.unitF w) (.unitF (.snoc w (.unitF w)))
def higherType : IsType B Γ higher := .piF (arrType w) (arrType (.snoc w (arrType w)))
def low : HasType B Γ ident arr := .lam (.unitF w) (.var (.snoc w (.unitF w)) 0)
def high : HasType B Γ ident higher := .lam (arrType w) (.var (.snoc w (arrType w)) 0)

theorem distinct : ¬ Nonempty (TyEq B Γ arr higher) := by
  rintro ⟨e⟩
  cases invert (piParameters e).1

def application : Fork B Γ (.lam .unit) (.app (.lam .unit) ident) :=
  let p := arrType w
  let q := higherType w
  let x := Derivation.lam p (.unit (.snoc w p))
  let y := Derivation.lam q (.unit (.snoc w q))
  ⟨.pi arr .unit, .pi higher .unit, x, y,
   fun ⟨e⟩ => distinct ⟨(piParameters e).1⟩,
   .app x (low w), .app y (high w),
   .piBeta p (.unit (.snoc w p)) (low w), .piBeta q (.unit (.snoc w q)) (high w)⟩

def firstProjection : Fork B Γ (.pair .unit ident) (.fst (.pair .unit ident)) :=
  let p := Derivation.unitF w
  let r := arrType (.snoc w p)
  let s := higherType (.snoc w p)
  let x := Derivation.pair p r (.unit w) (low w)
  let y := Derivation.pair p s (.unit w) (high w)
  ⟨.sigma .unit arr, .sigma .unit higher, x, y,
   fun ⟨e⟩ => distinct ⟨(sigmaParameters e).2⟩,
   .fst x, .fst y, .fstBeta p r (.unit w) (low w), .fstBeta p s (.unit w) (high w)⟩

def secondProjection : Fork B Γ (.pair ident .unit) (.snd (.pair ident .unit)) :=
  let p := arrType w
  let q := higherType w
  let r := Derivation.unitF (.snoc w p)
  let s := Derivation.unitF (.snoc w q)
  let x := Derivation.pair p r (low w) (.unit w)
  let y := Derivation.pair q s (high w) (.unit w)
  ⟨.sigma arr .unit, .sigma higher .unit, x, y,
   fun ⟨e⟩ => distinct ⟨(sigmaParameters e).1⟩,
   .snd x, .snd y,
   .sndBeta p r (low w) (.unit w) (.tyRefl (.unitF w)),
   .sndBeta q s (high w) (.unit w) (.tyRefl (.unitF w))⟩

abbrev sectionTerm : Tm S n m := .extLam (.full .unit) .unit

def evaluation : Fork B Γ sectionTerm (.eval sectionTerm .unit) := by
  let u : Shape (Cube.unit (S := S)) := .full .unit
  let z : Shape (Cube.unit (S := S)) := .empty .unit
  let d : WFContext (B.over u) (Γ.ps .weaken) := w.rebase (.enter w.wf u)
  let c : WFContext (B.over z) (Γ.ps .weaken) := w.rebase (.enter w.wf z)
  let i : Shape.Inclusion T z u := .ofEmpty u
  let j : Shape.Inclusion T u u := .refl u
  let f := Derivation.extIntro i w (.unitF d) (.unit c) (.unit d) (.refl (.unit c))
  let g := Derivation.extIntro j w (.unitF d) (.unit d) (.unit d) (.refl (.unit d))
  let t : Holds B (u.atPoint .unit) := ⟨w.wf,.truth⟩
  refine ⟨.ext z u .unit .unit, .ext u u .unit .unit, f, g, ?_,
    f.extApp .unit t, g.extApp .unit t,
    .extBeta i w (.unitF d) (.unit c) (.unit d) (.refl (.unit c)) .unit t,
    .extBeta j w (.unitF d) (.unit d) (.unit d) (.refl (.unit d)) .unit t⟩
  rintro ⟨e⟩
  unfold u z Shape.full Shape.empty at e
  cases invert e

end RSTT.Descent.Examples
