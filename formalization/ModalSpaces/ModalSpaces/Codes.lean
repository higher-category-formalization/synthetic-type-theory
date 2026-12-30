import ModalSpaces.Criterion

/-!
# Strictly stable space-valued Π codes

A backward condition concerns the display of the domain over its current
context. Its stability under substitution permits a rule for ordinary
codes, preserving the exact chosen name after inclusion.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000

namespace CodesPi

variable {X W V : Double.{u+1}} {a : Codes.Code X} {b : Codes.Code (Codes.Extend a)}

abbrev display (a : Codes.Code X) := Sec.drop Codes.d a
abbrev Against (a : Codes.Code X) := Backward (display a)

theorem pull (ha : Against a) (g : Hom W X) : Against (a.comp g) :=
  fun Z => ((Maps.join Codes.d a g).lifts (Transfer.Geometric.pinAt Z 1)).mp
    (Backward.pull ha g Z)

abbrev Space (X : Double.{u+1}) := Hom X Spaces.{u}

theorem recognized (a : Codes.Code X) :
    tests.Pass (display a) ↔ ∃ b : Space X, embed.comp b = a :=
  by
    rw [← factors]
    constructor
    · exact fun h j => ((Maps.join generic horns.inclusion a).lifts _).mp (h j)
    · exact fun h j => ((Maps.join generic horns.inclusion a).lifts _).mpr (h j)

theorem positive (a : Space X) : tests.Pass (display (embed.comp a)) :=
  (recognized _).mpr ⟨a,rfl⟩

private abbrev family (b : Codes.Code (Codes.Extend a)) :=
  dependent (display a) (display b)

private def expose (g : Hom W X) (s : Sec (family b) g) :
    Codes.Term (b.comp (lift Codes.d a g)) :=
  let r := untranspose s
  let i := (Maps.join Codes.d a g).source.inv
  ⟨(Sec.var Codes.d b).map.comp (r.map.comp i),by
    apply Hom.ext
    intro m n z
    exact (r.map.app (i.app z)).property.trans
      (congrArg b.app (Hom.at r.lies (i.app z)))⟩

private def close (g : Hom W X) (s : Sec (family b) g) :
    Sec Codes.d ((Codes.pi b).comp g) :=
  let r := Codes.lam (a := a.comp g) (expose g s)
  ⟨r.map,r.lies.trans (Codes.pi_pull b g)⟩

private theorem expose_surj (g : Hom W X) (c : Codes.Term (b.comp (lift Codes.d a g))) :
    ∃ s : Sec (family b) g, expose g s = c := by
  let j := (Maps.join Codes.d a g).source
  let t : Body (display b) (display a) g :=
    ⟨Sec.extend (Sec.var (display a) g).map ⟨c.map.comp j.hom, by
      apply Hom.ext
      intro m n x
      exact (Hom.at c.lies (j.hom.app x)).trans
        (congrArg b.app (Subtype.ext (Prod.ext x.property.symm rfl)))⟩, rfl⟩
  refine ⟨transpose t,Sec.ext ?_⟩
  let read := fun r : Body (display b) (display a) g =>
    (Sec.var Codes.d b).map.comp (r.map.comp j.inv)
  exact congrArg read (Split.beta t)

private theorem section_surj (g : Hom W X) (z : Sec Codes.d ((Codes.pi b).comp g)) :
    ∃ s : Sec (family b) g, close g s = z := by
  let d := b.comp (lift Codes.d a g)
  let w : Codes.Term (Codes.pi (a := a.comp g) d) :=
    ⟨z.map,z.lies.trans (Codes.pi_pull b g).symm⟩
  obtain ⟨s,h⟩ := expose_surj (b := b) g (Codes.applyAt w)
  refine ⟨s,Sec.ext ?_⟩
  have e : Codes.lam (a := a.comp g) (expose g s) = w :=
    (congrArg (Codes.lam (a := a.comp g) (b := d)) h).trans (Codes.pi_eta w)
  exact congrArg (fun t : Codes.Term (Codes.pi (a := a.comp g) d) => t.map) e

private theorem close_pull (g : Hom W X) (s : Sec (family b) g) (i : Hom V W) :
    close (g.comp i) (s.pull i) = (close g s).pull i := by
  apply Sec.ext
  exact Codes.lam_pull (a := a.comp g) (expose g s) i

theorem ordinary_product (ha : Against a) (hb : tests.Pass (display b)) :
    tests.Pass (display (Codes.pi b)) := by
  have h := product_left (pull_fibration Codes.d a genericReedy) ha hb
  intro j
  let i := grow.{u+1} (tests.inc j)
  apply changeSource (growComparison.{u+1} (tests.inc j)).symm
  have hi : Lifts i (family b) := changeSource (growComparison _) _ (h j)
  apply (lifts_iff _ _).mpr
  intro g
  apply ((pullback Codes.d (Codes.pi b)).extendsOver g i).mpr
  intro z
  obtain ⟨s,hs⟩ := section_surj (b := b) (g.comp i) z
  obtain ⟨y,hy⟩ := (lifts_iff i _).mp hi g s
  exact ⟨close g y, (close_pull g y i).symm.trans ((congrArg (close (g.comp i)) hy).trans hs)⟩

variable {c : Space (Codes.Extend a)}

theorem factor (ha : Against a) (c : Space (Codes.Extend a)) :
    ∃ r : Space X, embed.comp r = Codes.pi (embed.comp c) :=
  (recognized _).mp (ordinary_product ha (positive c))

def pi (ha : Against a) (c : Space (Codes.Extend a)) : Space X :=
  Classical.choose (factor ha c)

theorem pi_el (ha : Against a) (c : Space (Codes.Extend a)) :
    embed.comp (pi ha c) = Codes.pi (embed.comp c) :=
  Classical.choose_spec (factor ha c)

theorem pi_pull (ha : Against a) (c : Space (Codes.Extend a)) (g : Hom W X) :
    pi (pull ha g) (c.comp (lift Codes.d a g)) = (pi ha c).comp g := by
  apply cancel
  exact (pi_el _ _).trans ((Codes.pi_pull (embed.comp c) g).trans
    (congrArg (fun f => Hom.comp f g) (pi_el ha c).symm))

abbrev El (c : Space X) := Codes.el (embed.comp c)
abbrev Term (c : Space X) := Codes.Term (embed.comp c)

theorem el_pull (c : Space X) (g : Hom W X) : El (c.comp g) = (El c).pull g := rfl

def lam (ha : Against a) (z : Term c) : Term (pi ha c) :=
  ⟨(Codes.lam z).map,(Codes.lam z).lies.trans (pi_el ha c).symm⟩

def app (ha : Against a) (z : Term (pi ha c)) : Term c :=
  Codes.applyAt (a := a) (b := embed.comp c) ⟨z.map,z.lies.trans (pi_el ha c)⟩

theorem beta (ha : Against a) (z : Term c) : app ha (lam ha z) = z :=
  Codes.pi_beta (a := a) (b := embed.comp c) z

theorem eta (ha : Against a) (z : Term (pi ha c)) : lam ha (app ha z) = z :=
  Sec.ext (congrArg (fun t : Codes.Term (Codes.pi (a := a) (embed.comp c)) => t.map)
    (Codes.pi_eta (a := a) (b := embed.comp c)
    ⟨z.map,z.lies.trans (pi_el ha c)⟩))

theorem lam_pull (ha : Against a) (z : Term c) (g : Hom W X) :
    (lam (pull ha g) (c := c.comp (lift Codes.d a g)) (z.pull (lift Codes.d a g))).map =
      (lam ha z).map.comp g :=
  Codes.lam_pull (a := a) (b := embed.comp c) z g

theorem app_pull (ha : Against a) (z : Term (pi ha c)) (g : Hom W X) :
    app (pull ha g) (c := c.comp (lift Codes.d a g))
      ⟨z.map.comp g,(z.pull g).lies.trans (congrArg embed.comp (pi_pull ha c g).symm)⟩ =
        (app ha z).pull (lift Codes.d a g) :=
  Codes.apply_pull (a := a) (b := embed.comp c)
    ⟨z.map,z.lies.trans (pi_el ha c)⟩ g

end CodesPi
end
end RSTT.Simplicial.DirectedUniverse.Modal
