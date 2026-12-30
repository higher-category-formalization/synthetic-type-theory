import RezkGeometry.Legs

/-! The two inverse factors are interpreted over the same generic edge. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

variable {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {ρ : PSub sig 0 0} {τ : TSub sig 0 0 m}
  {x y z : Hom W X}

variable (d : Arrow W X)

abbrev edgeVar (d : Arrow W X) (e : Env (stage B) m W) (k : Fin m) :=
  e.vars k = Tagged.Elem.mk (edge h d.x d.y).tag (curry d.f)

theorem reverseVar :
    Tagged.Elem.mk (d.back h).tag ((fresh (d.back h).forget).map) =
    Tagged.Elem.mk (edge h (d.y.comp (d.down h)) (d.x.comp (d.down h))).tag (curry (d.rev h)) :=
  congrArg (Tagged.Elem.mk (d.back h).tag) (curry_uncurry _).symm

theorem bothName (l : Legal (@(model h).table) Γ e)
    (t : Segal.Edge B Γ (.symbol 0 ρ τ) (.var i) (.var j) (.var k))
    (p : Vertex h e i d.x) (q : Vertex h e j d.y) (r : edgeVar h d e k) :
    Named (@(model h).table) e (Fillers.data (.symbol 0 ρ τ) (.var i) (.var j) (.var k)) (d.both h) := by
  let a := homForm t.tgt t.src
  let b := t.wk a
  let c := reverseEdge t
  let u := lineName h l t.tgt t.src q p
  let y := l.snoc WF.nil u
  have p' := Vertex.wk h (Z := d.back h) p
  have q' := Vertex.wk h (Z := d.back h) q
  have w : LineTerm h (e.extend (d.back h)) (.var k.succ) (d.f.comp (over (d.down h) Line)) := by
    refine varLine h y b p' q' ?_
    have j' := congrArg (fun z => Tagged.Elem.pull z (d.down h)) r
    exact j'.trans (congrArg (Tagged.Elem.mk (d.back h).tag) (by
      change (curry d.f).comp (d.down h) = _
      apply uncurry_inj
      rw [uncurry_pre,uncurry_curry,uncurry_curry]))
  have v : LineTerm h (e.extend (d.back h)) (.var 0) (d.rev h) :=
    varLine h y c q' p' (reverseVar h d)
  have g := cellName h y b c (idEdge b.src) (d.leftSides h) w v (idLine h y b.src p')
  have f := cellName h y c b (idEdge b.tgt) (d.rightSides h) v w (idLine h y b.tgt q')
  have z : Named (@(model h).table) e (rdata (.symbol 0 ρ τ) (.var i) (.var j) (.var k)) (d.R h) :=
    .sigma u f
  exact .sigma (.sigma u g) (z.shift WF.nil (d.L h))

abbrev objects := T h terminal
abbrev objVar := element h terminal
abbrev ys := T h (objects h).total
abbrev yVar := element h (objects h).total
abbrev xVar := (objVar h).comp (ys h).projection
abbrev lines := edge h (xVar h) (yVar h)
abbrev lineBase := (lines h).projection

def generic : Arrow (lines h).total X :=
  ⟨(xVar h).comp (lineBase h),(yVar h).comp (lineBase h),Pasting.Edge.read h (xVar h) (yVar h) (.id _),
    Pasting.Edge.fromPoint h _ _ _,Pasting.Edge.toPoint h _ _ _⟩

abbrev choices := (generic h).both h
abbrev overY := (lines h).sigma (choices h)
abbrev overX := (ys h).sigma (overY h)
abbrev root : Env (stage B) 0 terminal.{u} := ⟨Free.empty,Fin.elim0⟩
abbrev envX := root.extend (objects h)
abbrev envY := (envX h).extend (ys h)
abbrev envF := (envY h).extend (lines h)
abbrev cx : Ctx sig 0 1 := Ctx.nil.snoc Free.X
abbrev cy := cx.snoc (Free.X.sub TSub.shift)
abbrev cf := cy.snoc (outgoing (Free.X.sub TSub.shift) (.var 0))

def baseForm : IsType B .nil Free.X := Free.formation
abbrev aY := (Free.X.sub TSub.shift).sub TSub.shift
def tX : HasType B cy (.var 1) aY := baseForm.newest.wk (baseForm.wk baseForm)
def tY : HasType B cy (.var 0) aY := (baseForm.wk baseForm).newest
def arrowInput : Segal.Edge B cf (aY.sub TSub.shift) (.var 2) (.var 1) (.var 0) :=
  let t := homForm tX tY
  ⟨tX.wk t,tY.wk t,by have u := t.newest; rw [hom_sub] at u; exact u⟩

theorem nameX : Named (@(model h).table) root Free.X (objects h) := tag h _ _ _
theorem nameY : Named (@(model h).table) (envX h) (Free.X.sub TSub.shift) (ys h) := tag h _ _ _
theorem legalY : Legal (@(model h).table) cy (envY h) := by
  have l : Legal (@(model h).table) .nil root := fun i => Fin.elim0 i
  exact (l.snoc WF.nil (nameX h)).snoc WF.nil (nameY h)

theorem nameF : Named (@(model h).table) (envY h) (outgoing (Free.X.sub TSub.shift) (.var 0)) (lines h) :=
  lineName h (legalY h) tX tY (Vertex.wk h (Z := ys h) (newest h root)) (newest h (envX h))

theorem nameData : Named (@(model h).table) (envF h)
    (data (aY.sub TSub.shift) (.var 2) (.var 1) (.var 0)) (choices h) := by
  refine bothName h (generic h) ((legalY h).snoc WF.nil (nameF h)) arrowInput ?_ ?_ ?_
  · exact Vertex.wk h (Z := lines h) (Vertex.wk h (Z := ys h) (newest h root))
  · exact Vertex.wk h (Z := lines h) (newest h (envX h))
  · exact congrArg (Tagged.Elem.mk (lines h).tag) (curry_uncurry _).symm

theorem nameSource : Named (@(model h).table) (envX h)
    (source (Free.X.sub TSub.shift) (.var 0)) (overX h) :=
  .sigma (nameY h) (.sigma (nameF h) (nameData h))

theorem nameAll : Named (@(model h).table) root (allData Free.X)
    ((objects h).pi ((ys h).pi ((lines h).pi (choices h)))) :=
  .pi (nameX h) (.pi (nameY h) (.pi (nameF h) (nameData h)))

end
end RSTT.Simplicial.Split.Classified
