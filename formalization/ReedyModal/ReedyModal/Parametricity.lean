import ReedyModal.Base

/-! The structure homomorphism principle for pointed spaces and the
polymorphic identity example of Gratzer–Weinberger–Buchholtz. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}

namespace Pointed
variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}

def point (a : Hom Γ Spaces.{u}) (x : Hom Γ Marked.{u}) (hx : pointed.comp x = a) :
    Hom Γ (total a) :=
  Sec.extend (.id _) ⟨Inverse.raw.comp x, by
    exact (congrArg (fun f => Hom.comp f x) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp hx)⟩

theorem decode_point (x : Hom Γ Marked.{u}) (hx : pointed.comp x = a) :
    (Inverse.decode a).tag.comp (point a x hx) = x :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at hx.symm z) rfl)

def output (f : Hom (total a) (total b)) (x : Hom Γ Marked.{u}) (hx : pointed.comp x = a) :=
  (Inverse.decode b).tag.comp (f.comp (point a x hx))

theorem realizing (f : Hom (total a) (total b)) (h : (Inverse.proj b).comp f = Inverse.proj a)
    (x : Hom Γ Marked.{u}) (hx : pointed.comp x = a) :
    ∃ e : Hom Γ (Lines Marked.{u}),
      (postAt intervalObject pointed).comp e = curry (line f h) ∧
      (atEnd _ 0).comp e = x ∧ (atEnd _ 1).comp e = output f x hx := by
  refine ⟨(chosenLift f h).comp (point a x hx),?_,?_,?_⟩
  · exact congrArg (fun z => Hom.comp z (point a x hx)) (lies f h)
  · exact (congrArg (fun z => Hom.comp z (point a x hx)) (Inverse.starts f h)).trans
      (decode_point x hx)
  · exact congrArg (fun z => Hom.comp z (point a x hx)) (finishes f h)

structure Relative {Γ : Double.{u+1}} (a : Hom Γ Spaces.{u})
    (f g : Hom Γ Marked.{u}) extends Deformation f g where
  fixed : pointed.comp run = a.comp (fst Γ Vertical.interval)

theorem compare {r s : Hom Γ (Lines Marked.{u})} {l : Hom Γ (Lines Spaces.{u})}
    (hr : (postAt intervalObject pointed).comp r = l)
    (hs : (postAt intervalObject pointed).comp s = l)
    (h : (atEnd _ 0).comp r = (atEnd _ 0).comp s) :
    Nonempty (Relative ((atEnd _ 1).comp l) ((atEnd _ 1).comp r) ((atEnd _ 1).comp s)) := by
  have e : (a29 pointed).comp r = (a29 pointed).comp s :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at (hr.trans hs.symm) z) (Hom.at h z))
  obtain ⟨k,hk⟩ := Deformation.connect (Transport.starts generic_left) e
  have j : (postAt intervalObject pointed).comp k.run = l.comp (fst Γ Vertical.interval) :=
    (congrArg (Sec.drop pointed (atEnd _ 0)).comp hk).trans
      (congrArg (fun t => Hom.comp t (fst Γ Vertical.interval)) hr)
  exact ⟨⟨⟨(atEnd _ 1).comp k.run,congrArg (atEnd _ 1).comp k.start,
    congrArg (atEnd _ 1).comp k.finish⟩,congrArg (atEnd _ 1).comp j⟩⟩

theorem natural (T : Hom Marked.{u} Marked.{u}) (hT : pointed.comp T = pointed)
    (f : Hom (total a) (total b)) (h : (Inverse.proj b).comp f = Inverse.proj a)
    (x : Hom Γ Marked.{u}) (hx : pointed.comp x = a) :
    Nonempty (Relative b (T.comp (output f x hx)) (output f (T.comp x)
      ((congrArg (fun t => Hom.comp t x) hT).trans hx))) := by
  have hy : pointed.comp (T.comp x) = a := (congrArg (fun t => Hom.comp t x) hT).trans hx
  obtain ⟨r,hr,r₀,r₁⟩ := realizing f h x hx
  obtain ⟨s,hs,s₀,s₁⟩ := realizing f h (T.comp x) hy
  have e : (postAt intervalObject pointed).comp ((postAt intervalObject T).comp r) =
      curry (line f h) :=
    (congrArg (fun t => (postAt intervalObject t).comp r) hT).trans hr
  have v : (atEnd _ 0).comp ((postAt intervalObject T).comp r) = (atEnd _ 0).comp s :=
    (congrArg T.comp r₀).trans s₀.symm
  have c := compare e hs v
  have z : (atEnd _ 1).comp (curry (line f h)) = b := (at_curry _ _).trans (final f h)
  have y : (atEnd _ 1).comp ((postAt intervalObject T).comp r) = T.comp (output f x hx) :=
    congrArg T.comp r₁
  rw [z,y,s₁] at c
  exact c

/-- Apply naturality to the constant endomorphism at the generic point.
This avoids a separate choice of code for the terminal space. -/
theorem polymorphic_identity (T : Hom Marked.{u} Marked.{u})
    (hT : pointed.comp T = pointed) : Nonempty (Relative pointed T (.id _)) := by
  let x := Hom.id Marked.{u}
  let f : Hom (total pointed) (total pointed) := (point pointed x rfl).comp (Inverse.proj pointed)
  have k := natural T hT f rfl x rfl
  have left : output f x rfl = x := decode_point x rfl
  have right : output f (T.comp x) hT = x := decode_point x rfl
  rw [left, right] at k
  exact k

end Pointed
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
