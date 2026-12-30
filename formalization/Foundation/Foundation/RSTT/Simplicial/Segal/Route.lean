import Foundation.RSTT.Simplicial.Segal.FaceTransport
import Foundation.RSTT.Ordinary.Derived.Identity.Cancellation
import Foundation.RSTT.Simplicial.Segal.Whiskering

/-!
# The path (5.17) and its four specified triangles

The associator is a parameter of the motive. Only the initial value
uses the calculation of the particular associator of 5.9.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

def asCell (A : Ty sig n m) (c x y z f g a p : Tm sig n m) : Tm sig n m :=
  .app (triangleMap A x z f g (comp c x y z f g) (cell c x y z f g) a) p

theorem asCell_sub (A : Ty sig n m) (c x y z f g a p : Tm sig n m) (σ : TSub sig n m l) :
    (asCell A c x y z f g a p).sub σ =
    asCell (A.sub σ) (c.sub σ) (x.sub σ) (y.sub σ) (z.sub σ)
      (f.sub σ) (g.sub σ) (a.sub σ) (p.sub σ) := by
  simp only [asCell, triangleMap, Tm.sub, Tm.pathMap_sub, hom_sub, triangles_sub, comp_sub]
  rfl

def asCellTyped {p : Tm sig n m} (t : HasType B Γ c (isSegal A))
    (l : Edge B Γ A x y f) (r : Edge B Γ A y z g)
    (e : HasType B Γ p (.path (hom A x z) (comp c x y z f g) a)) :
    TwoCell B Γ A x y z f g a (asCell A c x y z f g a p) :=
  let k : Edge B Γ A x z a := ⟨l.src, r.tgt, e.regular.out.openPath.2.2⟩
  ⟨l,r,k,(triangleMapTyped l r (composeEdge t l r) (composeCell t l r) k).applyArrow e⟩

structure Spine (n m : Nat) where
  A : Ty sig n m
  c : Tm sig n m
  x : Tm sig n m
  y : Tm sig n m
  z : Tm sig n m
  w : Tm sig n m
  f : Tm sig n m
  g : Tm sig n m
  h : Tm sig n m

namespace Spine
variable (S : Spine n m)

def sub (σ : TSub sig n m l) : Spine n l :=
  ⟨S.A.sub σ, S.c.sub σ, S.x.sub σ, S.y.sub σ, S.z.sub σ, S.w.sub σ,
    S.f.sub σ, S.g.sub σ, S.h.sub σ⟩

theorem drop (a b : Tm sig n m) : (S.sub TSub.dropTwo).sub (TSub.two a b) = S := by
  simp only [sub, Ty.drop_two, Tm.drop_two]

abbrev fg := comp S.c S.x S.y S.z S.f S.g
abbrev gh := comp S.c S.y S.z S.w S.g S.h
abbrev left (b : Tm sig n m) := comp S.c S.x S.y S.w S.f b
abbrev right (a : Tm sig n m) := comp S.c S.x S.z S.w a S.h
abbrev long := hom S.A S.x S.w
abbrev source := hom S.A S.x S.z
abbrev target := hom S.A S.y S.w

def whiskerQ (b q : Tm sig n m) :=
  Tm.ap S.target S.long (pre S.c S.x S.y S.w S.f) S.gh b q

def whiskerP (a p : Tm sig n m) :=
  Tm.ap S.source S.long (post S.c S.x S.z S.w S.h) S.fg a p

/-- The first step is backwards, from ℓ ∘ f to (h ∘ g) ∘ f. -/
def route (α a b d p q r : Tm sig n m) :=
  Tm.concat S.long (S.left b) (S.left S.gh) d
    (.back S.long (S.left S.gh) (S.left b) (S.whiskerQ b q))
    (.concat S.long (S.left S.gh) (S.right a) d
      (.concat S.long (S.left S.gh) (S.right S.fg) (S.right a) α (S.whiskerP a p)) r)

def problem (α a b d p q r : Tm sig n m) : Ty sig n m :=
  Shell.fill S.A
    (asCell S.A S.c S.x S.y S.z S.f S.g a p)
    (asCell S.A S.c S.y S.z S.w S.g S.h b q)
    (asCell S.A S.c S.x S.z S.w a S.h d r)
    (asCell S.A S.c S.x S.y S.w S.f b d (S.route α a b d p q r))

theorem problem_sub (α a b d p q r : Tm sig n m) (σ : TSub sig n m l) :
    (S.problem α a b d p q r).sub σ =
      (S.sub σ).problem (α.sub σ) (a.sub σ) (b.sub σ) (d.sub σ)
        (p.sub σ) (q.sub σ) (r.sub σ) := by
  simp only [problem, Shell.fill_sub, asCell_sub, route, Tm.concat_sub, Tm.back_sub,
    whiskerQ, whiskerP, Tm.ap_sub, post_sub, pre_sub, source, target, long,
    left, right, fg, gh, sub, hom_sub, comp_sub]

structure Typed (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (S : Spine n m) (α : Tm sig n m) where
  segal : HasType B Γ S.c (isSegal S.A)
  first : Edge B Γ S.A S.x S.y S.f
  second : Edge B Γ S.A S.y S.z S.g
  third : Edge B Γ S.A S.z S.w S.h
  path : HasType B Γ α (.path S.long (S.left S.gh) (S.right S.fg))

namespace Typed
variable {S : Spine n m} {α p q r : Tm sig n m} (t : Typed B Γ S α)
include t

def subst (s : TypedSubst B Γ Δ σ) : Typed B Δ (S.sub σ) (α.sub σ) :=
  ⟨by simp only [sub, ← isSegal_sub]; exact t.segal.replace s, t.first.sub s,
   t.second.sub s, t.third.sub s, by
     have e := t.path.replace s
     simp only [Judgment.sub, Ty.sub, long, hom_sub] at e
     exact e⟩

def routeTyped (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b))
    (k : HasType B Γ r (.path S.long (S.right a) d)) :
    HasType B Γ (S.route α a b d p q r) (.path S.long (S.left b) d) :=
  let l := composition t.segal t.first (composeEdge t.segal t.second t.third)
  let h := composition t.segal (composeEdge t.segal t.first t.second) t.third
  (l.preAp t.first.arrow v).back.concat ((t.path.concat (h.postAp u t.third.arrow)).concat k)

def form (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b))
    (k : HasType B Γ r (.path S.long (S.right a) d)) :
    IsType B Γ (S.problem α a b d p q r) :=
  let U := asCellTyped t.segal t.first t.second u
  let V := asCellTyped t.segal t.second t.third v
  (Shell.mk U V (asCellTyped t.segal U.diag t.third k)
    (asCellTyped t.segal t.first V.diag (t.routeTyped u v k))).form

end Typed
end Spine

end RSTT.Simplicial.Segal
