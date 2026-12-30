import Diagrams.Start
import Foundation.RSTT.Simplicial.Segal.Pasting

/-!
# Gluing on the three shape decompositions in 5.5

Every cell is in one of the two images. The cover is preserved by
arbitrary products on the left. Agreement is tested on cells of
the overlap, so no coherent choice of an inverse image is needed.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Interpretation
universe u
noncomputable section

variable {A B C : Double.{0}} {i : Hom A C} {j : Hom B C}
  {W E : Double.{u}}

structure Cover (i : Hom A C) (j : Hom B C) : Prop where
  first : ∀ {m n} {x y : A.level m n}, i.app x = i.app y → x = y
  second : ∀ {m n} {x y : B.level m n}, j.app x = j.app y → x = y
  all : ∀ {m n} (z : C.level m n), (∃ x, i.app x = z) ∨ (∃ y, j.app y = z)

namespace Cover
variable (c : Cover i j)
  (f : Hom (prod W A) E) (g : Hom (prod W B) E)

def Agrees (i : Hom A C) (j : Hom B C)
    (f : Hom (prod W A) E) (g : Hom (prod W B) E) : Prop :=
  ∀ {m n} (w : W.level m n) (x : A.level m n) (y : B.level m n),
    i.app x = j.app y → f.app (w,x) = g.app (w,y)

variable (a : Agrees i j f g)

def Matches {m n} (i : Hom A C) (j : Hom B C)
    (f : Hom (prod W A) E) (g : Hom (prod W B) E)
    (w : W.level m n) (z : C.level m n) (v : E.level m n) : Prop :=
  (∀ x, i.app x = z → f.app (w,x) = v) ∧
  (∀ y, j.app y = z → g.app (w,y) = v)

include c a in
theorem choose {m n} (w : W.level m n) (z : C.level m n) :
    ∃ v, Matches i j f g w z v := by
  rcases c.all z with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨f.app (w,x),fun u h => congrArg (fun t => f.app (w,t)) (c.first h),
      fun y h => (a w x y h.symm).symm⟩
  · exact ⟨g.app (w,y),fun x h => a w x y h,
      fun u h => congrArg (fun t => g.app (w,t)) (c.second h)⟩

def glue : Hom (prod W C) E where
  app z := (c.choose f g a z.1 z.2).choose
  nat := by
    intro k l m n s t z
    obtain ⟨w,r⟩ := z
    rcases c.all r with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ((c.choose f g a _ _).choose_spec.1 _ (i.nat s t x)).symm.trans
        ((f.nat s t (w,x)).trans (congrArg (E.pull s t) ((c.choose f g a _ _).choose_spec.1 x rfl)))
    · exact ((c.choose f g a _ _).choose_spec.2 _ (j.nat s t y)).symm.trans
        ((g.nat s t (w,y)).trans (congrArg (E.pull s t) ((c.choose f g a _ _).choose_spec.2 y rfl)))

theorem left : (c.glue f g a).comp (base W i) = f :=
  Hom.ext fun z => ((c.choose f g a _ _).choose_spec.1 z.2 rfl).symm

theorem right : (c.glue f g a).comp (base W j) = g :=
  Hom.ext fun z => ((c.choose f g a _ _).choose_spec.2 z.2 rfl).symm

include c in
theorem ext {x y : Hom (prod W C) E}
    (l : x.comp (base W i) = y.comp (base W i))
    (r : x.comp (base W j) = y.comp (base W j)) : x = y := by
  apply Hom.ext
  intro m n z
  obtain ⟨w,t⟩ := z
  rcases c.all t with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact Hom.at l (w,p)
  · exact Hom.at r (w,p)

end Cover

abbrev Ends := horiz (shape boundary₁)
abbrev Line := horiz (shape Segal.line)
abbrev Horn := horiz (shape horn₂₁)
abbrev Rim := horiz (shape Segal.rim)
abbrev Triangle := horiz (shape Segal.triangle)

def endIn : Shape.Inclusion theory boundary₁ Segal.line := ⟨.truth⟩
abbrev endsIn := horizontal (inclusion endIn)
abbrev rimIn := horizontal (inclusion Segal.rimIn)
abbrev hornIn := horizontal (inclusion horn₂₁InSimplex)

def low : Hom Families.one Ends where
  app {m _n} _ := ⟨.atom (0 : Fin (m+2)),.atom trivial,Or.inl rfl⟩
  nat i _ _ := Subtype.ext (congrArg Val.atom (Interval.pull_zero i).symm)

def high : Hom Families.one Ends where
  app {m _n} _ := ⟨.atom (Fin.last (m+1)),.atom trivial,Or.inr rfl⟩
  nat i _ _ := Subtype.ext (congrArg Val.atom (Interval.pull_last i).symm)

theorem endsCover : Cover low high where
  first _ := rfl
  second _ := rfl
  all z := by
    rcases z.property.2 with h|h
    · exact Or.inl ⟨(),Subtype.ext h⟩
    · exact Or.inr ⟨(),Subtype.ext h.symm⟩

theorem separate {m n} (x y : Families.one.level m n) : low.app x ≠ high.app y := by
  intro h
  have e : (0 : Fin (m+2)) = Fin.last (m+1) :=
    Val.atom.inj (congrArg Subtype.val h)
  have := congrArg Fin.val e
  simp at this

abbrev start := endsIn.comp low
abbrev finish := endsIn.comp high

def bottom : Hom Line Horn where
  app {m _n} t := ⟨.pair t.val (.atom (0 : Fin (m+2))),.pair t.property.1 (.atom trivial),Or.inr rfl⟩
  nat i _ _ := Subtype.ext (congrArg (Val.pair _) (congrArg Val.atom (Interval.pull_zero i).symm))

def side : Hom Line Horn where
  app {m _n} t := ⟨.pair (.atom (Fin.last (m+1))) t.val,.pair (.atom trivial) t.property.1,Or.inl rfl⟩
  nat i _ _ := Subtype.ext (congrArg (fun x => Val.pair (.atom x) _) (Interval.pull_last i).symm)

def long : Hom Line Rim where
  app t := ⟨.pair t.val t.val,.pair t.property.1 t.property.1,Or.inl rfl⟩
  nat _ _ _ := rfl

abbrev short : Hom Horn Rim :=
  horizontal (inclusion (Shape.Inclusion.unionRight diagonal horn₂₁ (T := theory)))

theorem eta {m} {x : Value m} (p : (chain m).Sorted (Simplicial.power 2) x) :
    Val.pair x.fst x.snd = x := by
  cases p
  rfl

theorem hornCover : Cover bottom side where
  first h := Subtype.ext (Val.pair.inj (congrArg Subtype.val h)).1
  second h := Subtype.ext (Val.pair.inj (congrArg Subtype.val h)).2
  all z := by
    have s := z.property.1.projections
    rcases z.property.2 with h|h
    · refine Or.inr ⟨⟨z.val.snd,s.2,True.intro⟩,Subtype.ext ?_⟩
      exact (congrArg (fun x => Val.pair x z.val.snd) h.symm).trans (eta z.property.1)
    · refine Or.inl ⟨⟨z.val.fst,s.1,True.intro⟩,Subtype.ext ?_⟩
      exact (congrArg (Val.pair z.val.fst) h.symm).trans (eta z.property.1)

theorem rimCover : Cover long short where
  first h := Subtype.ext (Val.pair.inj (congrArg Subtype.val h)).1
  second h := Subtype.ext (congrArg (fun z => z.val) h)
  all z := by
    rcases z.property.2 with h|h
    · refine Or.inl ⟨⟨z.val.fst,z.property.1.projections.1,True.intro⟩,Subtype.ext ?_⟩
      exact (congrArg (Val.pair z.val.fst) h.symm).trans (eta z.property.1)
    · exact Or.inr ⟨⟨z.val,z.property.1,h⟩,rfl⟩

end
end RSTT.Simplicial.Split.Parameter.Pasting
