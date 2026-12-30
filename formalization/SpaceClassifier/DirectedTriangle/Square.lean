import DirectedTriangle.Coordinates

/-! An iterated degree-one collage over a square.
Restricting along u ≤ t gives the two-arrow weighted limit. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


variable {Γ A B C : Double.{u}} {p : Hom A Γ} {q : Hom B Γ} {r : Hom C Γ}
  {f : Hom A B} {g : Hom B C}

abbrev param (r : Hom C Γ) := Families.over r intervalObject

def rebase (r : Hom C Γ) : Classification (param r) r where
  name := fst _ _
  tag := fst _ _
  comm := rfl
  solve x z _ := (z,x.2)
  over _ _ h := Prod.ext h rfl
  tagged _ _ _ := rfl
  ext _ _ h v := Prod.ext v (congrArg (fun z : Γ.level _ _ × Arrow _ 1 => z.2) h)

def next (f : Hom A B) (g : Hom B C) : Hom (collage f) (prod C intervalObject) :=
  pair (g.comp (target f)) (index f)

abbrev square (f : Hom A B) (g : Hom B C) (r : Hom C Γ) :=
  display (next f g) (param r)

theorem next_eq (f : Hom A B) (e : r.comp g = q) :
    (param r).comp (next f g) = display f q :=
  Hom.ext fun z => Prod.ext (Hom.at e z.value) rfl

theorem square_left (hp : tests.Pass p) (hq : tests.Pass q) (hr : tests.Pass r)
    (e : q.comp f = p) (d : r.comp g = q) :
    tests.Pass (square f g r) :=
  closed (closed hp hq e) (tests.pull (rebase r) hr) (next_eq f d)

universe t
def small (S : Presentation.{v} p) (T : Presentation.{w} q) (U : Presentation.{t} r)
    (e : q.comp f = p) (d : r.comp g = q) : Presentation.{max v w t} (square f g r) :=
  slots (slots S T e) ((rebase r).present U) (next_eq f d)

variable {Γ : Double.{u+1}} {a b c : Hom Γ Spaces.{u}}
  (f : Hom (total a) (total b)) (g : Hom (total b) (total c))
  (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b)


namespace Corners
variable {m n : ℕ}

def pins (Γ : Double.{u+1}) :=
  glue ((pinAt _ 0).comp (ends Γ)) ((pinAt _ 1).comp (pinAt Γ 1))

def detect (Γ : Double.{u+1}) : Image (pins Γ) where
  find {m n} z := open Classical in
    if h : z.2 = (constAt 0 : Arrow m 1) then
      (image Γ).find z.1 |>.map fun w => ⟨.inl w.val,Prod.ext w.property h.symm⟩
    else if e : z.2 = (constAt 1 : Arrow m 1) ∧ z.1.2 = (constAt 1 : Arrow m 1) then
      some ⟨.inr z.1.1,Prod.ext (Prod.ext rfl e.2.symm) e.1.symm⟩
    else none
  hit := by
    intro m n x
    have h : (constAt 1 : Arrow m 1) ≠ constAt 0 :=
      fun e => (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun y : Arrow m 1 => y 0) e)
    cases x with
    | inl x => simp [pins,glue,pinAt,(image Γ).hit,Hom.comp]
    | inr x => simp [pins,glue,pinAt,h,Hom.comp]

def names (a b c : Hom Γ Spaces.{u}) := glue (Inverse.join a b) c
abbrev code (a b c : Hom Γ Spaces.{u}) := tests.inclusion.comp (names a b c)
abbrev low (a b c : Hom Γ Spaces.{u}) :
    Hom (Sec.context generic (Inverse.boundary a b)) (Sec.context generic (code a b c)) :=
  ⟨fun z => ⟨(.inl z.val.1,z.val.2),z.property⟩,fun _ _ _ => rfl⟩

abbrev high (a b c : Hom Γ Spaces.{u}) : Hom (total c) (Sec.context generic (code a b c)) :=
  ⟨fun z => ⟨(.inr z.val.1,z.val.2),z.property⟩,fun _ _ _ => rfl⟩

def endCell : Hom (total c) (collage (next f g)) :=
  (last (next f g)).comp (pinAt _ 1)

def tag : Hom (Sec.context generic (code a b c)) (collage (next f g)) where
  app := by
    rintro m n ⟨⟨x|x,z⟩,h⟩
    · exact (first (next f g)).app ((sideTag f).app ⟨(x,z),h⟩)
    · exact (endCell f g).app ⟨(x,z),h⟩
  nat := by
    rintro k l m n i j ⟨⟨x|x,z⟩,h⟩
    · exact ((first (next f g)).comp (sideTag f)).nat i j ⟨(x,z),h⟩
    · exact (endCell f g).nat i j ⟨(x,z),h⟩

abbrev rep := square f g (proj c)

theorem comm (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (rep f g).comp (tag f g) = (pins Γ).comp (Sec.drop generic (code a b c)) := by
  apply Hom.ext
  rintro m n ⟨⟨x|x,z⟩,h⟩
  · exact Prod.ext (Hom.at ((congrArg (fun k => Hom.comp k (sideTag f)) (next_eq f d)).trans
      (side_comm f e)) ⟨(x,z),h⟩) rfl
  · rfl

theorem lower (d : (proj c).comp g = proj b)
    (x : (sides Γ).level m n) (z : Cell (next f g) m n)
    (h : (rep f g).app z = (pins Γ).app (.inl x)) :
    (display f (proj b)).app (z.atZero (congrArg Prod.snd h)) = (ends Γ).app x :=
  (Hom.at (next_eq f d).symm _).trans ((congrArg (param (proj c)).app
    (z.atZero_eq (congrArg Prod.snd h))).trans (congrArg Prod.fst h))

def align (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    Classification (Sec.drop generic (code a b c)) (rep f g) where
  name := pins Γ
  tag := tag f g
  comm := comm f g e d
  solve := by
    rintro m n (x|x) z h
    · exact (low a b c).app ((alignment f e).solve x _ (lower f g d x z h))
    · exact (high a b c).app z.value.1
  over := by
    rintro m n (x|x) z h
    · exact congrArg Sum.inl ((alignment f e).over x _ (lower f g d x z h))
    · exact congrArg Sum.inr (congrArg Prod.fst (congrArg Prod.fst h))
  tagged := by
    rintro m n (x|x) z h
    · exact (congrArg (first (next f g)).app
        ((alignment f e).tagged x _ (lower f g d x z h))).trans (first_eq z (congrArg Prod.snd h))
    · refine Eq.trans (congrArg (last (next f g)).app ?_) (last_eq z (congrArg Prod.snd h))
      exact Prod.ext rfl (congrArg Prod.snd (congrArg Prod.fst h)).symm
  ext := by
    rintro m n ⟨⟨x,z⟩,h⟩ ⟨⟨y,w⟩,k⟩ eq t
    change x = y at eq
    subst y
    refine Subtype.ext (Prod.ext rfl ?_)
    cases x with
    | inl x =>
      let y₀ := (sideTag f).app ⟨(x,z),h⟩
      let y₁ := (sideTag f).app ⟨(x,w),k⟩
      have v : y₀ = y₁ := ((collage f).id y₀).symm.trans
        ((Cell.congr (x := (first (next f g)).app y₀) (y := (first (next f g)).app y₁) t rfl rfl).trans
          ((collage f).id y₁))
      exact congrArg (Sec.var generic (Inverse.boundary a b)).map.app
        ((alignment f e).ext ⟨(x,z),h⟩ ⟨(x,w),k⟩ rfl v)
    | inr x =>
      exact congrArg (fun v : Cell (next f g) m n => (elt c).app v.value.1) t

def slotsGrid (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :=
  Triangle.small ((decode a).present tests.smallFamily)
    ((decode b).present tests.smallFamily) ((decode c).present tests.smallFamily) e d

end Corners

def grid (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    Classification (square f g (proj c)) pointed.{u} :=
  tests.classify (Align.realign (Corners.align f g e d) (Corners.detect Γ)
    (Corners.slotsGrid f g e d)) (square_left (pass a) (pass b) (pass c) e d)

namespace Corners

theorem named (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (grid f g e d).name.comp (pins Γ) = names a b c :=
  Hom.ext fun z => Subtype.ext (Hom.at (Align.names (align f g e d) (detect Γ)
    (slotsGrid f g e d)) z)

theorem tagged (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (grid f g e d).tag.comp (tag f g) = (decode (names a b c)).tag :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at
    ((congrArg (grid f g e d).name.comp (comm f g e d)).trans
      (congrArg (fun k => Hom.comp k (Sec.drop generic (code a b c))) (named f g e d))) z)
    (Hom.at (Align.tags (align f g e d) (detect Γ) (slotsGrid f g e d)) z))

theorem tagA (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (grid f g e d).tag.comp ((first (next f g)).comp (first f)) = (decode a).tag :=
  congrArg (fun k => Hom.comp k ((low a b c).comp (leftEmb a b))) (tagged f g e d)

theorem tagB (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (grid f g e d).tag.comp ((first (next f g)).comp (last f)) = (decode b).tag :=
  congrArg (fun k => Hom.comp k ((low a b c).comp (rightEmb a b))) (tagged f g e d)

theorem tagC (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (grid f g e d).tag.comp (endCell f g) = (decode c).tag :=
  congrArg (fun k => Hom.comp k (high a b c)) (tagged f g e d)

end Corners

def coordinates {X : Double} (s : Bool) :
    Hom (prod X (region s)) (prod (prod X intervalObject) intervalObject) :=
  ⟨fun z => ((z.1,z.2.t),z.2.u),fun _ _ _ => rfl⟩

def shaped (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) (s : Bool) :=
  (grid f g e d).name.comp (coordinates s)

theorem shaped_on_spine (e : (proj b).comp f = proj a) (d : (proj c).comp g = proj b) :
    (shaped f g e d false).comp (base Γ inc) = shaped f g e d true := rfl

end
end RSTT.Simplicial.DirectedUniverse.Triangle
