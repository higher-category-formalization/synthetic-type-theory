import UniverseExtension.Maps

/-! Compare maps on classified families with maps on small decoded probes. -/
namespace RSTT.Simplicial.UniverseExtension.Decode
open Transfer Transfer.Double Families Families.Universe
universe u
variable {A B : Double.{u}} (a : Hom A Codes.{u})

def value : Hom (Decode.Space a) Total := (Sec.var generic (horns.inclusion.comp a)).map.comp (comparison a).inv

theorem value_lies : generic.comp (value a) = (horns.inclusion.comp a).comp (project a) :=
  Hom.ext fun z => ((comparison a).inv.app z).property

theorem separate {k l : Nat} {x y : (Decode.Space a).level k l}
    (h : (project a).app x = (project a).app y) (e : (value a).app x = (value a).app y) :
    x = y := by
  have t : (comparison a).inv.app x = (comparison a).inv.app y := Subtype.ext (Prod.ext h e)
  exact ((comparison a).right x).symm.trans ((congrArg (comparison a).hom.app t).trans
    ((comparison a).right y))

/-- The same family, decoded at the larger level using the classifier. -/
def expand : Double.Equiv (Decode.Space a) (Sec.context Maps.family a) :=
  let c := horns.inclusion.comp a
  let G := (pullback generic c).factor horns.inclusion a rfl
  (Double.Equiv.mk (comparison a).inv (comparison a).hom (comparison a).right
    (comparison a).left).trans G.comparison

variable {a} {b : Hom B Codes.{u}} (i : Hom A B) (h : b.comp i = a)

include h in
theorem along_project : (project b).comp (along i h) = i.comp (project a) := by
  apply Hom.ext
  intro k l x
  unfold along
  exact congrArg (raw b).app ((comparison b).left _)

include h in
theorem along_value : (value b).comp (along i h) = value a := by
  apply Hom.ext
  intro k l x
  unfold along
  exact congrArg (Sec.var generic (horns.inclusion.comp b)).map.app ((comparison b).left _)

/-- Restriction of the small decoded family is a pullback. -/
def square : Double.Equiv (Decode.Space a) (Sec.context (project b) i) where
  hom := Sec.extend (project a) ⟨along i h,along_project i h⟩
  inv := (comparison a).hom.comp (Sec.extend (Sec.drop (project b) i)
    ⟨(value b).comp (Sec.var (project b) i).map,by
      apply Hom.ext; intro k l x
      exact (Hom.at (value_lies b) x.val.2).trans
        ((congrArg (horns.inclusion.comp b).app x.property).trans
          (congrArg horns.inclusion.app (Hom.at h x.val.1)))⟩)
  left := by
    intro k l x
    refine Eq.trans ?_ ((comparison a).right x)
    apply congrArg (comparison a).hom.app
    exact Subtype.ext (Prod.ext rfl (Hom.at (along_value i h) x))
  right := by
    intro k l x
    let z : (Sec.context generic (horns.inclusion.comp a)).level k l :=
      ⟨(x.val.1,(value b).app x.val.2),(Hom.at (value_lies b) x.val.2).trans
        ((congrArg (horns.inclusion.comp b).app x.property).trans
          (congrArg horns.inclusion.app (Hom.at h x.val.1)))⟩
    have p := congrArg (raw a).app ((comparison a).left z)
    apply Subtype.ext
    refine Prod.ext p (separate b ?_ ?_)
    · exact (Hom.at (along_project i h) ((comparison a).hom.app z)).trans
        ((congrArg i.app p).trans x.property.symm)
    · exact (Hom.at (along_value i h) ((comparison a).hom.app z)).trans
        (congrArg (Sec.var generic (horns.inclusion.comp a)).map.app ((comparison a).left z))

end RSTT.Simplicial.UniverseExtension.Decode
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Families Families.Universe Decode
universe u
variable {A B : Double.{u}} {a b : Hom A U.{u}}

def action (f : FunctionOn a b) : Hom (Decode.Space a) (Decode.Space b) :=
  (expand b).inv.comp ((total f).comp (expand a).hom)

def action_square (f : FunctionOn a b) : Comparison (action f) (total f) :=
  ⟨expand _,expand _,fun _ => (expand b).right _⟩

theorem action_over (f : FunctionOn a b) :
    (project b).comp (action f) = project a :=
  Hom.ext fun x => congrArg (Sec.drop family b).app ((action_square f).comm x)

def encode (t : Hom (Decode.Space a) (Decode.Space b)) (h : (project b).comp t = project a) :
    FunctionOn a b :=
  ⟨(Sec.var family b).map.comp ((expand b).hom.comp (t.comp (expand a).inv)),by
    apply Hom.ext
    intro k l x
    let z := (expand a).inv.app x
    exact ((expand b).hom.app (t.app z)).property.trans
      (congrArg b.app (Hom.at h z))⟩

theorem encode_eq (t : Hom (Decode.Space a) (Decode.Space b)) (h : (project b).comp t = project a) :
    action (encode t h) = t := by
  apply Hom.ext; intro k l x
  refine Eq.trans ?_ ((expand b).left (t.app x))
  apply congrArg (expand b).inv.app
  exact Subtype.ext (Prod.ext (Hom.at h x).symm
    (congrArg ((Sec.var family b).map.comp ((expand b).hom.comp t)).app ((expand a).left x)))

theorem read_value (t : Hom A Object.{u}) {k l : Nat}
    (x : (Decode.Space (source.comp t)).level k l) :
    (value (target.comp t)).app ((action (read t)).app x) =
      ((read t).map.app ((expand (source.comp t)).hom.app x)).val.2 :=
  congrArg (fun z => z.val.2.val.2) ((action_square (read t)).comm x)

theorem ext_action (i : Hom A B) {s : Hom B Object.{u}} {t : Hom A Object.{u}}
    (hs : (source.comp s).comp i = source.comp t)
    (ht : (target.comp s).comp i = target.comp t)
    (h : ∀ {k l} (x : (Decode.Space (source.comp t)).level k l),
      (value (target.comp s)).app ((action (read s)).app ((along i hs).app x)) =
        (value (target.comp t)).app ((action (read t)).app x)) : s.comp i = t := by
  apply Maps.ext (s := s.comp i) (t := t) hs ht
  intro k l x y hx hy
  let z := (expand (source.comp t)).inv.app (m := k) (n := l) ⟨(x,y),hy⟩
  have yz := (expand (source.comp t)).right (m := k) (n := l) ⟨(x,y),hy⟩
  have sz : (expand (source.comp s)).hom.app ((along i hs).app z) = ⟨(i.app x,y),hx⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact Hom.at (along_project i hs) z
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (congrArg (source.comp s).app (Hom.at (along_project i hs) z)).trans hx.symm
      · exact (Hom.at (along_value i hs) z).trans (congrArg (fun z => z.val.2.val.2) yz)
  have H := h z
  rw [read_value,read_value,sz,yz] at H
  apply Subtype.ext
  refine Prod.ext ?_ H
  exact (Hom.at (read s).lies ⟨(i.app x,y),hx⟩).trans ((Hom.at ht x).trans
    (Hom.at (read t).lies ⟨(x,y),hy⟩).symm)

end RSTT.Simplicial.UniverseExtension.Maps
