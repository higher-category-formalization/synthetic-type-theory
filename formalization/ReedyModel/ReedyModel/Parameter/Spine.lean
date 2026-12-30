import ReedyModel.Parameter.Cover

/-!
# Endpoint, elbow and frame terms on a generalized input

The two endpoints of a line determine the boundary. Agreement of two
successive lines gives the elbow. The outside arrow and the elbow give
the rim. All three computations are valid over every parameter object.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Interpretation
universe u
noncomputable section
variable {W V E : Double.{u}} {C : Double.{0}}

def pin (W : Double.{u}) (j : Hom Families.one C) : Hom W (prod W C) :=
  pair (.id _) (j.comp (Families.unique W))

abbrev Path (W E : Double.{u}) := Hom (prod W Line) E
abbrev src (f : Path W E) := f.comp (pin W start)
abbrev tgt (f : Path W E) := f.comp (pin W finish)

def ends (x y : Hom W E) : Hom (prod W Ends) E :=
  endsCover.glue (x.comp (fst _ _)) (y.comp (fst _ _))
    (fun _ _ _ h => (separate _ _ h).elim)

theorem ends_low (x y : Hom W E) : (ends x y).comp (pin W low) = x :=
  congrArg (fun p => Hom.comp p (pin W (.id Families.one)))
    (endsCover.left (x.comp (fst _ _)) (y.comp (fst _ _))
      (fun _ _ _ h => (separate _ _ h).elim))

theorem ends_high (x y : Hom W E) : (ends x y).comp (pin W high) = y :=
  congrArg (fun p => Hom.comp p (pin W (.id Families.one)))
    (endsCover.right (x.comp (fst _ _)) (y.comp (fst _ _))
      (fun _ _ _ h => (separate _ _ h).elim))

theorem endpoints (x y : Hom V E) (u : Hom W V) (f : Path W E) :
    f.comp (base W endsIn) = (ends x y).comp (over u Ends) ↔
      src f = x.comp u ∧ tgt f = y.comp u := by
  constructor
  · intro h
    exact ⟨(congrArg (fun k => Hom.comp k (pin W low)) h).trans
      (congrArg (fun k => Hom.comp k u) (ends_low x y)),
      (congrArg (fun k => Hom.comp k (pin W high)) h).trans
      (congrArg (fun k => Hom.comp k u) (ends_high x y))⟩
  · rintro ⟨l,r⟩
    apply endsCover.ext
    · exact Hom.ext fun z => (Hom.at l z.1).trans (Hom.at (ends_low x y) (u.app z.1)).symm
    · exact Hom.ext fun z => (Hom.at r z.1).trans (Hom.at (ends_high x y) (u.app z.1)).symm

structure Spine (W E : Double.{u}) where
  f : Path W E
  g : Path W E
  mid : tgt f = src g

namespace Spine
variable (s : Spine W E)

@[ext] theorem ext {s t : Spine W E} (f : s.f = t.f) (g : s.g = t.g) : s = t := by
  cases s
  cases t
  congr

def pull (u : Hom V W) : Spine V E :=
  ⟨s.f.comp (over u Line),s.g.comp (over u Line),congrArg (fun p => Hom.comp p u) s.mid⟩

theorem agrees : Cover.Agrees bottom side s.f s.g := by
  intro m n w x y h
  have p := Val.pair.inj (congrArg Subtype.val h)
  have l : x = finish.app (m := m) (n := n) () := Subtype.ext p.1
  have r : y = start.app (m := m) (n := n) () := Subtype.ext p.2.symm
  subst x y
  exact Hom.at s.mid w

def elbow : Hom (prod W Horn) E := hornCover.glue s.f s.g s.agrees

theorem on_bottom : s.elbow.comp (base W bottom) = s.f := hornCover.left s.f s.g s.agrees
theorem on_side : s.elbow.comp (base W side) = s.g := hornCover.right s.f s.g s.agrees

def read (k : Hom (prod W Horn) E) : Spine W E :=
  ⟨k.comp (base W bottom), k.comp (base W side),rfl⟩

theorem read_elbow : read s.elbow = s := ext s.on_bottom s.on_side

theorem elbow_read (k : Hom (prod W Horn) E) : (read k).elbow = k :=
  hornCover.ext (read k).on_bottom (read k).on_side

theorem elbow_pull (u : Hom V W) : (s.pull u).elbow = s.elbow.comp (over u Horn) := by
  apply hornCover.ext
  · exact (s.pull u).on_bottom.trans (congrArg (fun k => Hom.comp k (over u Line)) s.on_bottom.symm)
  · exact (s.pull u).on_side.trans (congrArg (fun k => Hom.comp k (over u Line)) s.on_side.symm)

variable (d : Path W E) (x : src d = src s.f) (z : tgt d = tgt s.g)

include x z in
theorem overlap : Cover.Agrees long short d s.elbow := by
  intro m n w a b h
  rcases hornCover.all b with ⟨r,rfl⟩|⟨r,rfl⟩
  · have p := Val.pair.inj (congrArg Subtype.val h)
    have e : a = r := Subtype.ext p.1
    have t : a = start.app (m := m) (n := n) () := Subtype.ext p.2
    subst r a
    exact (Hom.at x w).trans (Hom.at s.on_bottom (w,_)).symm
  · have p := Val.pair.inj (congrArg Subtype.val h)
    have e : a = r := Subtype.ext p.2
    have t : a = finish.app (m := m) (n := n) () := Subtype.ext p.1
    subst r a
    exact (Hom.at z w).trans (Hom.at s.on_side (w,_)).symm

def frame : Hom (prod W Rim) E := rimCover.glue d s.elbow (s.overlap d x z)

theorem on_long : (s.frame d x z).comp (base W long) = d :=
  rimCover.left d s.elbow (s.overlap d x z)

theorem on_short : (s.frame d x z).comp (base W short) = s.elbow :=
  rimCover.right d s.elbow (s.overlap d x z)

end Spine
end
end RSTT.Simplicial.Split.Parameter.Pasting
