import FlatParameters.EdgeCocartArguments

/-! Type the fixed-side restriction directly from a section and its corner path. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Outer
open TT TT.Form TT.Induction Disjunction
open Promotion
open Promotion.Geometry (edges)
open ShortEdges (Frame actual)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Corner
open Matching (destination endpoint common moving transportBody)
def z := free 2
def t := fst z
def aa := edge actual A
def xx := edge actual X
def i := free 3
def line := actual.first t
def dest := destination actual t same
def base := app aa lo
def src := app line lo
def tgt := app dest lo
def goal := app xx lo

variable {Γ : Env} {Z : Expr}
variable (h : Judges ((env Γ).bind Z) (t 3) (triangles actual A 3))
include h

theorem destinationTyped : Judges ((env Γ).bind Z) (dest 3) (actual.sectionOf (diag actual A) 3) := by
  have j : Judges (((env Γ).bind Z).bind (I 3)) (i 4) (I 4) := .here
  have u : Judges (((env Γ).bind Z).bind (I 3)) (three t i i (app same i) 4) (two A i i 4) :=
    (((h.wk (I 3)).app j).app j).app ((Judges.basic .leSelf).app j)
  have v : Judges (((env Γ).bind Z).bind (I 3)) (app (diag actual A) i 4) (.univ 0) :=
    ((Judges.lam (Judges.basic .interval)
      ((((aVar Γ).wk Z).wk (I 3) |>.wk (I 4)).app .here |>.app .here))).app j
  exact .lam (.basic .interval) (u.conv v (.symm .beta))

theorem lineTyped : Judges ((env Γ).bind Z) (line 3) (actual.sectionOf aa 3) := by
  have j : Judges (((env Γ).bind Z).bind (I 3)) (i 4) (I 4) := .here
  have u : Judges (((env Γ).bind Z).bind (I 3)) (three t i lo (app low i) 4) (two A i lo 4) :=
    (((h.wk (I 3)).app j).app (.basic .lo)).app ((Judges.basic .botLe).app j)
  have v : Judges (((env Γ).bind Z).bind (I 3)) (app aa i 4) (.univ 0) :=
    ((Judges.lam (Judges.basic .interval)
      ((((aVar Γ).wk Z).wk (I 3) |>.wk (I 4)).app .here |>.app (.basic .lo)))).app j
  exact .lam (.basic .interval) (u.conv v (.symm .beta))

omit h in
theorem edgeTyped (Γ : Env) : Judges (env Γ) (xx 2) (actual.sectionOf aa 2) := by
  have j : Judges ((env Γ).bind (I 2)) (free 2 3) (I 3) := .here
  have u := (((xVar Γ).wk (I 2)).app j).app (.basic .lo)
  have v : Judges ((env Γ).bind (I 2)) (app aa (free 2) 3) (.univ 0) :=
    ((Judges.lam (Judges.basic .interval)
      ((((aVar Γ).wk (I 2)).wk (I 3)).app .here |>.app (.basic .lo)))).app j
  exact .lam (.basic .interval) (u.conv v (.symm .beta))

omit h in
theorem baseTyped (Γ : Env) : Judges (env Γ) (base 2) (.univ 0) :=
  ((Judges.lam (Judges.basic .interval)
    (((aVar Γ).wk (I 2)).app .here |>.app (.basic .lo)))).app (.basic .lo)

theorem commonTyped :
    Judges ((env Γ).bind Z) (common actual same t 3) (eq src tgt 3) := by
  have a : Judges ((env Γ).bind Z) (base 3) (.univ 0) := (baseTyped Γ).wk Z
  have v : Judges ((env Γ).bind Z) (src 3) (base 3) := (lineTyped h).app (.basic .lo)
  have w : Judges ((env Γ).bind Z) (tgt 3) (base 3) :=
    ((destinationTyped h).app (.basic .lo)).conv a (.trans .beta (.symm .beta))
  have u : Judges ((env Γ).bind Z) (two t lo lo 3)
      (arr (Horn.ord Promotion.meet lo lo) (two A lo lo) 3) :=
    (h.app (.basic .lo)).app (.basic .lo)
  have l : Judges ((env Γ).bind Z) (app low lo 3) (Horn.ord Promotion.meet lo lo 3) :=
    (Judges.basic .botLe).app (.basic .lo)
  have r : Judges ((env Γ).bind Z) (app same lo 3) (Horn.ord Promotion.meet lo lo 3) :=
    (Judges.basic .leSelf).app (.basic .lo)
  have e := ((((Judges.basic (g:=((env Γ).bind Z)) .orderUnique).app (.basic .lo)).app (.basic .lo)).app l).app r
  exact (Judges.ap (b:=two A lo lo 3) u l r e).conv (.ident a v w) (.two (.symm .beta) (.symm .beta))

def paired (q : Form) := pair (pointed actual A X) dest
  (moving transportBody actual same aa xx t q)
theorem pairTyped {q : Form} (e : Judges ((env Γ).bind Z) (q 3) (eq src goal 3)) :
    Judges ((env Γ).bind Z) (paired q 3) (pointed actual A X 3) := by
  have a : Judges ((env Γ).bind Z) (base 3) (.univ 0) := (baseTyped Γ).wk Z
  have v : Judges ((env Γ).bind Z) (src 3) (base 3) := (lineTyped h).app (.basic .lo)
  have w : Judges ((env Γ).bind Z) (tgt 3) (base 3) :=
    ((destinationTyped h).app (.basic .lo)).conv a (.trans .beta (.symm .beta))
  have j : Judges ((env Γ).bind Z) (goal 3) (base 3) := ((edgeTyped Γ).wk Z).app (.basic .lo)
  have k := ((((Matching.transportChecked.closed 0 ((env Γ).bind Z)).app a).app w).app v).app j
  have l : Judges ((env Γ).bind Z) (app (diag actual X) lo 3) (base 3) :=
    (Judges.lam (Judges.basic .interval)
      ((((xVar Γ).wk Z).wk (I 3)).app .here |>.app .here) |>.app (.basic .lo)).conv a (.symm .beta)
  exact .pack ((wSort Γ).wk Z) (destinationTyped h)
    (((k.app (commonTyped h)).app e).conv (.ident a w l) (.two (.refl _) (.trans .beta (.symm .beta))))

omit h in
theorem pathTyped (Γ : Env) :
    Judges ((env Γ).bind D) (ap (endpoint actual aa) (snd z) 3) (eq src goal 3) := by
  have v : Judges ((env Γ).bind D) (z 3) (D.wk 0) := .here
  have u : Judges ((env Γ).bind D) (t 3) (triangles actual A 3) := .fst v
  have d : Judges ((env Γ).bind D) (actual.sectionOf aa 3) (.univ 0) := by
    have x := Cocart.sidesReady Γ
    exact x.wk D
  have b : Judges ((env Γ).bind D) (endpoint actual aa 3) ((actual.sectionOf aa 3).fn (base 3)) :=
    .lam d ((Judges.here (Γ:=(env Γ).bind D) (a:=actual.sectionOf aa 3)).app (.basic .lo))
  have a := (baseTyped Γ).wk D
  have l := lineTyped u
  have r := (edgeTyped Γ).wk D
  exact (Judges.ap b l r (.snd v)).conv
    (.ident a (l.app (.basic .lo)) (r.app (.basic .lo))) (.two .beta .beta)
end Corner

theorem pTyped (Γ : Env) : Judges (env Γ) p (D.fn W) := by
  have v : Judges ((env Γ).bind D) (Corner.z 3) (D.wk 0) := .here
  have u : Judges ((env Γ).bind D) (Corner.t 3) (triangles actual A 3) := .fst v
  exact .lam (dTyped Γ) (Corner.pairTyped (q:=ap (Matching.endpoint actual Corner.aa)
    (snd Corner.z)) u (Corner.pathTyped Γ))

end RSTT.FlatParameters.Derivation.EdgeComposition.Outer
