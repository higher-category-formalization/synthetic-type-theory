import FlatParameters.CategoryConversion
import FlatParameters.FlatFiber
import TriangulatedSyntax.Applications
import TriangulatedSyntax.Gluing

/-! Directed gluing in an arbitrary telescope, including the large
parameter of diagrams in LICS §6.1. -/

namespace RSTT.FlatParameters.Directed
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

abbrev I := Expr.basic .interval
abbrev lo := Expr.basic .lo
abbrev hi := Expr.basic .hi

def condition (i : Expr) := Expr.two .ident i lo

/-- A small type for each parameter, even over a large context. -/
def glue (a b f i : Expr) :=
  Expr.bind .sigma b ((condition (i.wk 0)).fn (fiber (a.wk 0) (f.wk 0) (.var 0)))

def point (a f x : Expr) :=
  Expr.pack (fiber a f (.two .app f x)) x (.one .refl (.two .app f x))

def edge (a b f x i : Expr) :=
  Expr.pack (glue a b f i) (.two .app f x) (.bind .lam (condition i) ((point a f x).wk 0))

def start (z : Expr) := Expr.one .fst (.two .app (.one .snd z) (.one .refl lo))
def finish (z : Expr) := Expr.one .fst z

theorem sub_glue (s : Sub) (a b f i : Expr) :
    sub s (glue a b f i) = glue (sub s a) (sub s b) (sub s f) (sub s i) := by
  simp only [glue,condition,sub,sub_fn,sub_fiber,sub_wk]; rfl

theorem sub_edge (s : Sub) (a b f x i : Expr) :
    sub s (edge a b f x i) = edge (sub s a) (sub s b) (sub s f) (sub s x) (sub s i) := by
  simp only [edge,point,condition,sub,sub_glue,sub_fiber,sub_wk]

theorem beta (a f i y : Expr) :
    Expr.subst 0 y ((condition (i.wk 0)).fn (fiber (a.wk 0) (f.wk 0) (.var 0))) =
      (condition i).fn (fiber a f y) := by
  rw [← sub_replace,sub_fn,sub_fiber,condition,sub]
  simp only [sub_replace,Expr.subst,Expr.sub_wk]; rfl

variable {Γ : Env} {a b f x i z c d : Expr}
variable (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
  (hf : Judges Γ f (a.fn b))

include ha hb hf in
theorem glueTyped (hi : Judges Γ i I) : Judges Γ (glue a b f i) (.univ 0) :=
  .sigma hb (Judges.fn (i:=0) (j:=0)
    (.ident (.basic .interval) (hi.wk b) (.basic .lo))
    (fiberTyped (ha.wk b) (hb.wk b) (hf.wkFn b) .here))

include ha hb hf in
theorem edgeTyped (hx : Judges Γ x a) (hi : Judges Γ i I) :
    Judges Γ (edge a b f x i) (glue a b f i) := by
  have t := hf.applyFn hx
  have u := pairFiber ha hb hf t hx (Judges.refl t)
  refine .pack (glueTyped ha hb hf hi) t ?_
  rw [beta]
  exact .lam (.ident (.basic .interval) hi (.basic .lo)) (u.wk _)

theorem startTyped (hz : Judges Γ z (glue a b f lo)) : Judges Γ (start z) a := by
  have p := Judges.snd hz
  rw [beta] at p
  exact .fst (p.applyFn (.refl (.basic .lo)))

theorem finishTyped (hz : Judges Γ z (glue a b f hi)) : Judges Γ (finish z) b :=
  .fst hz

theorem startEdge (a b f x : Expr) :
    Conv (start (edge a b f x lo)) x := by
  refine Conv.trans (.one (.two .snd (.refl _))) (.trans (.one .beta) ?_)
  rw [Expr.sub_wk]
  exact .fst

theorem finishEdge (a b f x : Expr) :
    Conv (finish (edge a b f x hi)) (.two .app f x) := .fst

/-- Total and projection of the actual category code. -/
def total (c d : Expr) :=
  Expr.bind .sigma c (.one .fst (.two .app (d.wk 0) (.var 0)))

def project (c d : Expr) := Expr.bind .lam (total c d) (.one .fst (.var 0))

theorem sub_total (s : Sub) (c d : Expr) :
    sub s (total c d) = total (sub s c) (sub s d) := by
  simp only [total,sub,sub_wk]; rfl

theorem sub_project (s : Sub) (c d : Expr) :
    sub s (project c d) = project (sub s c) (sub s d) := by
  simp only [project,sub,sub_total]; rfl

variable (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat))

include hc hd in
theorem totalTyped : Judges Γ (total c d) (.univ 0) := by
  have v := (hd.wkFn c).applyFn .here
  rw [Expr.constant_wk TT.cat_typed.scope] at v
  exact .sigma (i:=0) (j:=0) hc (.fst v)

include hc hd in
theorem projectTyped : Judges Γ (project c d) ((total c d).fn c) :=
  .lam (totalTyped hc hd) (.fst (Judges.here (a:=total c d)))

def family (c d i : Expr) := glue (total c d) c (project c d) i
def sectionAt (c d x i : Expr) := edge (total c d) c (project c d) x i

theorem sub_family (s : Sub) (c d i : Expr) :
    sub s (family c d i) = family (sub s c) (sub s d) (sub s i) := by
  rw [family,sub_glue,sub_total,sub_project]; rfl

theorem sub_sectionAt (s : Sub) (c d x i : Expr) :
    sub s (sectionAt c d x i) = sectionAt (sub s c) (sub s d) (sub s x) (sub s i) := by
  rw [sectionAt,sub_edge,sub_total,sub_project]; rfl

include hc hd in
theorem familyTyped (hi : Judges Γ i I) : Judges Γ (family c d i) (.univ 0) :=
  glueTyped (totalTyped hc hd) hc (projectTyped hc hd) hi

include hc hd in
theorem sectionTyped (hx : Judges Γ x (total c d)) (hi : Judges Γ i I) :
    Judges Γ (sectionAt c d x i) (family c d i) :=
  edgeTyped (totalTyped hc hd) hc (projectTyped hc hd) hx hi

/-- The large variable binds a diagram C → Cat. The argument of glue
is literally the sum and projection used by the original programs. -/
def body := family (.var 2) (.var 1) (.var 0)
def unstraighten := TT.program TT.cat (.bind .lam I body)

theorem bodyEq : body = glue (TT.groth.wk 0) (.var 2) (TT.projection.wk 0) (.var 0) := rfl

theorem unstraightenTyped (Γ : Env) :
    Judges Γ unstraighten (TT.signature TT.cat (Expr.fn I (.univ 0))) := by
  have t : Judges (Γ.bind (.univ 0)) (TT.diagram TT.cat) (.univ 1) :=
    .pi (i:=0) (j:=1) .here (Categories.categoryTyped _)
  refine .lam (.typeU 0) (.lam t (.lam (.basic .interval) ?_))
  have d : Judges ((Γ.bind (.univ 0)).bind (TT.diagram TT.cat)) (.var 0)
      ((Expr.var 1).fn TT.cat) := by
    have w := Judges.here (Γ:=Γ.bind (.univ 0)) (a:=TT.diagram TT.cat)
    simp only [TT.diagram,Expr.wk,Expr.fn,Expr.constant_wk TT.cat_typed.scope] at w ⊢
    exact w
  have v := d.wkFn I
  rw [Expr.constant_wk TT.cat_typed.scope] at v
  exact familyTyped (Judges.here.wk _ |>.wk _) v .here

end RSTT.FlatParameters.Directed
