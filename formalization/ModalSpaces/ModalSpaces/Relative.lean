import DirectedTriangle.Composition
import DirectedInverse.Theorem

/-!
# Directed univalence over fixed endpoints

The inverse arrow constructor from the classifier gives a homotopy of
functions over both endpoints. Reflect that homotopy along the fiberwise
equivalence to obtain a homotopy of arrows over those same endpoints.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Inverse
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

namespace Relative
variable {X E B F : Double.{u}} {q : Hom F B} {f : Hom E F}

structure Over (p : Hom E B) (a b : Hom X E) extends Deformation a b where
  fixed : p.comp run = (p.comp a).comp (fst _ Vertical.interval)

def Over.pull {p : Hom E B} {a b : Hom X E} (h : Over p a b)
    {W : Double.{u}} (g : Hom W X) : Over p (a.comp g) (b.comp g) where
  run := deformAt h.toDeformation g
  start := initialAt h.toDeformation _
  finish := finalAt h.toDeformation _
  fixed := congrArg (fun z => Hom.comp z (Families.over g Vertical.interval)) h.fixed

abbrev Cylinder (q : Hom F B) (f : Hom E F) :=
  Sec.context (Vertical.paths q).source f
abbrev base (q : Hom F B) (f : Hom E F) :=
  Sec.drop (Vertical.paths q).source f
abbrev trace (q : Hom F B) (f : Hom E F) :=
  (Sec.var (Vertical.paths q).source f).map
abbrev target (q : Hom F B) (f : Hom E F) :=
  (Vertical.paths q).target.comp (trace q f)

theorem over_target (q : Hom F B) (f : Hom E F) :
    q.comp (target q f) = (q.comp f).comp (base q f) :=
  Hom.ext fun x => (Hom.at (Vertical.over_base q 1) x.val.2).trans
    ((Hom.at (Vertical.over_base q 0) x.val.2).symm.trans (congrArg q.app x.property))

theorem target_fib (hq : Fib q) (hp : Fib (q.comp f)) : Fib (target q f) := by
  let P := Vertical.paths q
  apply (hornTest _).mp
  intro m n j a b e
  let i := hornMap m n j
  obtain ⟨d,hd,he⟩ := (hornTest _).mpr hp m n j ((base q f).comp a) (q.comp b)
    ((congrArg (fun z => Hom.comp z a) (over_target q f).symm).trans (congrArg q.comp e))
  let s := Sec.extend (p := q) (a := q) (f.comp d) ⟨b,he.symm⟩
  have h : P.q.comp ((trace q f).comp a) = s.comp i :=
    Hom.ext fun z => Subtype.ext (Prod.ext
      ((a.app z).property.trans (congrArg f.app (Hom.at hd.symm z))) (Hom.at e z))
  obtain ⟨l,hl,hk⟩ := (hornTest _).mpr (Vertical.valid hq).endpoints m n j _ _ h
  exact ⟨Sec.extend d ⟨l,congrArg (Sec.drop q q).comp hk⟩,
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at hd z) (Hom.at hl z)),
    congrArg (Sec.var q q).map.comp hk⟩

theorem target_triv (hq : Fib q) (hp : Fib (q.comp f)) (hf : Levelwise f) :
    Triv (target q f) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr (target_fib hq hp)
  have : WeakEquivalence (map (base q f)) :=
    ((mem_trivialFibrations_iff _).mp
      ((c.triv _).mpr (pull_triv f (Vertical.valid hq).based))).2
  let i := (Vertical.paths q).reflAt f
  have h : map i ≫ map (base q f) = 𝟙 _ := rfl
  have : WeakEquivalence (map i) := weakEquivalence_of_postcomp_of_fac h
  have t : map i ≫ map (target q f) = map f :=
    congrArg map (congrArg (fun z => Hom.comp z f) (Vertical.paths q).tgt)
  unfold Levelwise at hf
  rw [← c.weak,← weakEquivalence_iff] at hf
  unfold Triv
  rw [← c.triv,mem_trivialFibrations_iff]
  exact ⟨inferInstance, weakEquivalence_of_precomp_of_fac t⟩

def path {a b : Hom X F} (h : Over q a b) : Hom X (Vertical.space q) :=
  Sec.extend (q.comp a) ⟨curry h.run,
    (congrArg curry h.fixed).trans (curry_pre (q.comp a) (fst _ _))⟩

theorem path_at {a b : Hom X F} (h : Over q a b) (t : Fin 2) :
    (Vertical.ev q t).comp (path h) = h.run.comp (V.endpoint _ t) :=
  congrArg (fun z => Hom.comp z (V.endpoint _ t)) (uncurry_curry h.run)

theorem reflect (hq : Fib q) (hp : Fib (q.comp f)) (hf : Levelwise f)
    {a b : Hom X E} (h : Over q (f.comp a) (f.comp b)) :
    Nonempty (Over (q.comp f) a b) := by
  let P := Vertical.paths q
  let i : Hom X (Cylinder q f) := Sec.extend a
    ⟨path h, (path_at h 0).trans h.start⟩
  let j := P.reflAt f
  have e : (target q f).comp i = (target q f).comp (j.comp b) :=
    ((path_at h 1).trans h.finish).trans
      (congrArg (fun z => Hom.comp z (f.comp b)) P.tgt.symm)
  obtain ⟨k,rel⟩ := Deformation.connect (target_triv hq hp hf) e
  let r := base q f
  refine ⟨⟨⟨r.comp k.run, congrArg r.comp k.start, congrArg r.comp k.finish⟩,?_⟩⟩
  exact (congrArg (fun z => Hom.comp z k.run) (over_target q f).symm).trans
    ((congrArg q.comp rel).trans (congrArg
      (fun z => Hom.comp z (i.comp (fst X Vertical.interval))) (over_target q f)))

end Relative

namespace Directed
open Triangle.Based RSTT.Simplicial.DirectedUniverse.Modal.Relative

theorem right : Nonempty (Over Triangle.Based.endpoints
    (Action.comparison.comp inverse.{u}) (.id _)) := by
  have h := (Acts.line (f := universal.{u}) (read_over _)).action
  rw [pack_read] at h
  obtain ⟨k,e⟩ := h
  exact ⟨⟨k,e⟩⟩

theorem left : Nonempty (Over Action.endpoints
    (inverse.comp Action.comparison.{u}) (.id _)) := by
  obtain ⟨r⟩ := right.{u}
  have hq : Fib Triangle.Based.endpoints.{u} := pull_fibration _ _ Maps.endpoints_fib
  exact Relative.reflect (f := Action.comparison) (a := inverse.comp Action.comparison)
    (b := .id _) hq Action.arrow_fib directed_univalence (r.pull Action.comparison)

end Directed
end
end RSTT.Simplicial.DirectedUniverse.Modal
