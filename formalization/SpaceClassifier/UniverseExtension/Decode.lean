import UniverseExtension.Small

/-! Decode level-u families over level-u diagrams in the same model category. -/
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Families Families.Universe
universe u v
variable {A B P Q : Double.{u}}

/-- Change the source of a pullback square by an isomorphism. -/
def precompose {X : Double.{v}} {p : Hom X A} (e : Double.Equiv X P)
    {q : Hom Q B} (F : Classification (p.comp e.inv) q) : Classification p q where
  name := F.name
  tag := F.tag.comp e.hom
  comm := by
    apply Hom.ext
    intro m n x
    exact (Hom.at F.comm (e.hom.app x)).trans (congrArg (F.name.comp p).app (e.left x))
  solve y z h := e.inv.app (F.solve y z h)
  over _ _ _ := F.over _ _ _
  tagged _ _ _ := (congrArg F.tag.app (e.right _)).trans (F.tagged _ _ _)
  ext := by
    intro m n x y h k
    have t : (p.comp e.inv).app (e.hom.app x) = (p.comp e.inv).app (e.hom.app y) := by
      change p.app (e.inv.app (e.hom.app x)) = p.app (e.inv.app (e.hom.app y))
      rw [e.left,e.left,h]
    exact (e.left x).symm.trans ((congrArg e.inv.app (F.ext _ _ t k)).trans (e.left y))

namespace Decode

abbrev Codes := Tests.codes.{u} horns

variable (a : Hom A Codes.{u})

def raw := Sec.drop generic (horns.inclusion.comp a)

def slots : Presentation.{u} (unique (Sec.context generic (horns.inclusion.comp a))) :=
  ((pullback generic (horns.inclusion.comp a)).present small).compose (direct (unique A))

def Space : Double.{u} := reduce (slots a)

def comparison : Double.Equiv (Sec.context generic (horns.inclusion.comp a)) (Space a) :=
  reduceIso (slots a)

def project : Hom (Space a) A := (raw a).comp (comparison a).inv

theorem test : HornTest (project a) := by
  let G := (pullback generic (horns.inclusion.comp a)).factor horns.inclusion a rfl
  have t : HornTest (raw a) := (horns_iff _).mp (horns.pull G horns.generic_pass)
  let e : Comparison (project a) (raw a) :=
    ⟨⟨(comparison a).inv,(comparison a).hom,(comparison a).right,(comparison a).left⟩,
      ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  exact fun m n j => (e.lifts _).mpr (t m n j)

variable {a} {d : Hom B Codes.{u}} (i : Hom A B)

/-- The restriction map of decoded families, including a prescribed
equality of the affected classifying maps. -/
def along (hd : d.comp i = a) : Hom (Space a) (Space d) :=
  (comparison d).hom.comp
    (Sec.extend (i.comp (project a))
      ⟨(Sec.var generic (horns.inclusion.comp a)).map.comp (comparison a).inv,by
        apply Hom.ext
        intro m n x
        exact (Hom.at (Sec.var generic (horns.inclusion.comp a)).lies
          ((comparison a).inv.app x)).trans
          (congrArg horns.inclusion.app (Hom.at hd ((project a).app x)).symm)⟩)

/-- A small display gives a code whose decoding recovers the display. -/
def code {q : Hom Q B} (R : Presentation.{u} q) (h : HornTest q) : Hom B Codes.{u} :=
  (horns.classify R ((horns_iff _).mpr h)).name

def recover {q : Hom Q B} (R : Presentation.{u} q) (h : HornTest q) :
    Double.Equiv Q (Space (code R h)) :=
  R.classification.comparison.trans (comparison (code R h))

theorem recover_over {q : Hom Q B} (R : Presentation.{u} q) (h : HornTest q) :
    (project (code R h)).comp (recover R h).hom = q :=
  Hom.ext fun x => congrArg (raw (code R h)).app
    ((comparison (code R h)).left (R.classification.comparison.hom.app x))

/-- Realignment preserves both the name on the boundary and the precise
map of decoded families there. -/
theorem align (im : Image i) {q : Hom Q B} (hq : HornTest q)
    (F : Classification (project a) q) (e : F.name = i) :
    ∃ (d : Hom B Codes.{u}) (hd : d.comp i = a) (b : Double.Equiv Q (Space d)),
      (project d).comp b.hom = q ∧ b.hom.comp F.tag = along i hd := by
  let G := precompose (p := raw a) (comparison a) F
  let j : Image G.name := e.symm ▸ im
  let R := Align.realign G j (direct q)
  have hd : (code R hq).comp i = a := by
    rw [← e]
    exact Hom.ext fun x => Subtype.ext (Hom.at (Align.names G j (direct q)) x)
  refine ⟨code R hq,hd,recover R hq,recover_over R hq,Hom.ext ?_⟩
  intro m n x
  apply congrArg (comparison (code R hq)).hom.app
  apply Subtype.ext
  apply Prod.ext
  · exact (Hom.at F.comm x).trans (Hom.at e _)
  · have h := Hom.at (Align.tags G j (direct q)) ((comparison a).inv.app x)
    change R.tag.app (F.tag.app ((comparison a).hom.app ((comparison a).inv.app x))) = _ at h
    rw [(comparison a).right] at h
    exact h

end Decode
end RSTT.Simplicial.UniverseExtension
