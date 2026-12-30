import DirectedInverse.Left

/-!
# Fixing both endpoints strictly

Realign the small slots simultaneously over the two disjoint endpoints.
This controls both the classifying map and its action on all elements of
the prescribed endpoint families.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {m n : ℕ}

def sides (Γ : Double.{v}) : Double.{v} where
  level m n := Γ.level m n ⊕ Γ.level m n
  pull i j := Sum.map (Γ.pull i j) (Γ.pull i j)
  id := by rintro _ _ (x|x) <;> simp [Γ.id]
  comp := by rintro _ _ _ _ _ _ i j a b (x|x) <;> simp [Γ.comp]

def leftSide (Γ : Double.{v}) : Hom Γ (sides Γ) :=
  ⟨.inl,fun _ _ _ => rfl⟩

def rightSide (Γ : Double.{v}) : Hom Γ (sides Γ) :=
  ⟨.inr,fun _ _ _ => rfl⟩

def join {Γ : Double.{v}} {Y : Double.{w}} (a b : Hom Γ Y) : Hom (sides Γ) Y where
  app := Sum.elim a.app b.app
  nat i j := by rintro (x|x); exact a.nat i j x; exact b.nat i j x

def ends (Γ : Double.{v}) := join (pinAt Γ 0) (pinAt Γ 1)

def image (Γ : Double.{v}) : Image (ends Γ) where
  find {m n} z := open Classical in
    if h : z.2 = (constAt 0 : Arrow m 1) then some ⟨.inl z.1,Prod.ext rfl h.symm⟩
    else if e : z.2 = (constAt 1 : Arrow m 1) then some ⟨.inr z.1,Prod.ext rfl e.symm⟩
    else none
  hit := by
    intro m n x
    have h : (constAt 1 : Arrow m 1) ≠ constAt 0 :=
      fun e => (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun y : Arrow m 1 => y 0) e)
    cases x <;> simp [ends,join,pinAt,h]

variable {Γ : Double.{u+1}}

abbrev total (a : Hom Γ Spaces.{u}) := Sec.context generic (tests.inclusion.comp a)
abbrev proj (a : Hom Γ Spaces.{u}) := Sec.drop generic (tests.inclusion.comp a)
abbrev elt (a : Hom Γ Spaces.{u}) := (Sec.var generic (tests.inclusion.comp a)).map

def decode (a : Hom Γ Spaces.{u}) : Classification (proj a) pointed :=
  (pullback generic (tests.inclusion.comp a)).factor tests.inclusion a rfl

theorem pass (a : Hom Γ Spaces.{u}) : tests.Pass (proj a) :=
  tests.pull (decode a) tests.generic_pass

variable {a b : Hom Γ Spaces.{u}} (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a)

def boundary (a b : Hom Γ Spaces.{u}) := tests.inclusion.comp (join a b)

def leftEmb (a b : Hom Γ Spaces.{u}) :
    Hom (total a) (Sec.context generic (boundary a b)) :=
  ⟨fun z => ⟨(.inl z.val.1,z.val.2),z.property⟩, fun _ _ _ => rfl⟩

def rightEmb (a b : Hom Γ Spaces.{u}) :
    Hom (total b) (Sec.context generic (boundary a b)) :=
  ⟨fun z => ⟨(.inr z.val.1,z.val.2),z.property⟩, fun _ _ _ => rfl⟩

def sideTag : Hom (Sec.context generic (boundary a b)) (collage f) where
  app := by
    rintro m n ⟨⟨x|x,z⟩,h⟩
    · exact (first f).app ⟨(x,z),h⟩
    · exact (last f).app ⟨(x,z),h⟩
  nat := by
    rintro k l m n i j ⟨⟨x|x,z⟩,h⟩
    · exact (first f).nat i j ⟨(x,z),h⟩
    · exact (last f).nat i j ⟨(x,z),h⟩

def solve (y : (sides Γ).level m n) (z : Cell f m n)
    (h : (display f (proj b)).app z = (ends Γ).app y) :
    (Sec.context generic (boundary a b)).level m n :=
  match y with
  | .inl _ => (leftEmb a b).app (z.atZero (congrArg Prod.snd h))
  | .inr _ => (rightEmb a b).app z.value

theorem side_comm (e : (proj b).comp f = proj a) :
    (display f (proj b)).comp (sideTag f) = (ends Γ).comp (Sec.drop generic (boundary a b)) := by
  apply Hom.ext
  rintro m n ⟨⟨x|x,z⟩,h⟩
  · exact Prod.ext (Hom.at e ⟨(x,z),h⟩) rfl
  · rfl

def alignment (e : (proj b).comp f = proj a) :
    Classification (Sec.drop generic (boundary a b)) (display f (proj b)) where
  name := ends Γ
  tag := sideTag f
  comm := side_comm f e
  solve := solve f
  over := by
    rintro m n (x|x) z h
    · let d : z.t = constAt 0 := congrArg Prod.snd h
      exact congrArg Sum.inl ((Hom.at e (z.atZero d)).symm.trans
        ((congrArg (proj b).app (z.atZero_eq d)).trans (congrArg Prod.fst h)))
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  tagged := by
    rintro m n (x|x) z h
    · exact first_eq z (congrArg Prod.snd h)
    · exact last_eq z (congrArg Prod.snd h)
  ext := by
    rintro m n ⟨⟨x,z⟩,h⟩ ⟨⟨y,w⟩,k⟩ eq g
    change x = y at eq
    subst y
    refine Subtype.ext (Prod.ext rfl ?_)
    cases x with
    | inl x =>
      let r : (total a).level m n := ⟨(x,z),h⟩
      let s : (total a).level m n := ⟨(x,w),k⟩
      have v : r = s := ((total a).id r).symm.trans
        ((Cell.congr (x := (first f).app r) (y := (first f).app s) g rfl rfl).trans
          ((total a).id s))
      exact congrArg (elt a).app v
    | inr x =>
      exact congrArg (fun v : Cell f m n => (elt b).app v.value) g

end
end RSTT.Simplicial.DirectedUniverse.Inverse
