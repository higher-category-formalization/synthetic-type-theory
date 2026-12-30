import Diagrams.Split.Cones

/-! The total object of the internal homotopy fiber is a mapping
path object, also in a varying ambient context. -/
namespace RSTT.Simplicial.Split.Fibers
open Transfer Double Families
universe u
variable {B E V F X : Double.{u}} {p : Hom E B} {q : Hom F V}
  {a : Hom X B} {b : Hom X V}

abbrev left (p : Hom E B) (a : Hom X B) := Sec.drop p a
abbrev right (q : Hom F V) (b : Hom X V) := Sec.drop q b

variable (Q : Paths q) (f : Sec q (b.comp (left p a)))
def total := Sec.extend (left p a) f

abbrev swap := Sec.context p (a.comp (right q b))
def side (q : Hom F V) (b : Hom X V) (p : Hom E B) (a : Hom X B) :
    Hom (swap (p := p) (a := a) (q := q) (b := b)) (Sec.context p a) :=
  lift p a (right q b)

def field : Hom (Sec.context p (a.comp (right q b))) (diagonals q) :=
  endpoints (f.pull (side q b p a)) ((Sec.var q b).pull (Sec.drop _ _))

abbrev name := (encode (field f)).map
abbrev space := Sec.context (sum p Q.q) (name f)
abbrev project := Sec.drop (sum p Q.q) (name f)

def fst : Hom (space Q f) (Sec.context p a) :=
  Sec.extend ((right q b).comp (project Q f)) ⟨
    (Sec.var p (proj p _)).map.comp ((inner p Q.q).comp (Sec.var _ _).map),by
      apply Hom.ext; intro k l z
      exact z.val.2.val.1.property.trans (congrArg (proj p _).app z.property)⟩

def path : Hom (space Q f) Q.H :=
  (Sec.var Q.q (ev p _)).map.comp (Sec.var _ _).map

theorem ends :
    Q.q.comp (path Q f) = (field f).comp
      (Sec.extend (project Q f) (p := p) (a := a.comp (right q b))
        ((Sec.var p a).pull (fst Q f))) := by
  apply Hom.ext; intro m n z
  let t := Sec.extend (project Q f) (p := p) (a := a.comp (right q b))
    ((Sec.var p a).pull (fst Q f))
  have e : z.val.2.val.1 = (toGeneric (field f)).app (t.app z) :=
    Subtype.ext (Prod.ext z.property rfl)
  exact z.val.2.property.trans ((congrArg (ev p _).app e).trans (Hom.at (compute (field f)) (t.app z)))

abbrev based := Sec.context Q.source f.map

def packPath : Hom (space Q f) (based Q f) :=
  Sec.extend (fst Q f) ⟨path Q f,congrArg (Sec.drop q q).comp (ends Q f)⟩

def endpoint : Hom (based Q f) (Sec.context q b) :=
  let d := Sec.drop Q.source f.map
  let h := (Sec.var Q.source f.map).map
  Sec.extend ((left p a).comp d) ⟨Q.target.comp h,by
    apply Hom.ext; intro m n z
    exact (Q.q.app (h.app z)).property.trans
      ((congrArg q.app z.property).trans (Hom.at f.lies z.val.1))⟩

def unpackPath : Hom (based Q f) (space Q f) :=
  let d := Sec.drop Q.source f.map
  let e := endpoint Q f
  let x : Sec p ((a.comp (right q b)).comp e) := (Sec.var p a).pull d
  let y : Sec Q.q (((field f).comp (lift p _ e)).comp (graph x)) :=
    ⟨(Sec.var Q.source f.map).map,Hom.ext fun z => Subtype.ext (Prod.ext z.property rfl)⟩
  Sec.extend e ⟨(tuple x y).map,(tuple x y).lies.trans (name_pull (field f) e)⟩

theorem pack_unpack : (packPath Q f).comp (unpackPath Q f) = .id _ := rfl

theorem unpack_pack : (unpackPath Q f).comp (packPath Q f) = .id _ := by
  apply Hom.ext; intro m n z
  have h : (endpoint Q f).app ((packPath Q f).app z) = z.val.1 :=
    Subtype.ext (Prod.ext rfl (congrArg (fun x => x.val.2) (Hom.at (ends Q f) z)))
  apply Subtype.ext
  refine Prod.ext h (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl))
  exact (Hom.at (name_pull (field f) (endpoint Q f)) ((packPath Q f).app z)).trans
    ((congrArg (name f).app h).trans z.property.symm)

def includePath := (unpackPath Q f).comp (Q.reflAt f.map)

theorem factor : (project Q f).comp (includePath Q f) = total f :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at Q.tgt (f.map.app z)))

variable (R : Paths (sum p Q.q))
abbrev equivSection :=
  Sec (function q R.predicate) (encode (p := q) (a := b) (Paths.code _ (name f))).map

theorem reads : Nonempty (equivSection Q f R) ↔ Nonempty (R.Contr (name f)) :=
  ⟨fun ⟨s⟩ => ⟨applyAt _ s⟩, fun ⟨t⟩ => ⟨lam t⟩⟩

end RSTT.Simplicial.Split.Fibers
