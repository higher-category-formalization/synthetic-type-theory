import TriangulatedModel.ChainImage

/-!
# A matching family on the cubical boundary

Evaluation on the image chain yields a map defined on the whole
cubical sieve. Its restriction to any simplex recovers the original
matching family.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


open LeanFormalizations.CompleteSegalSpaces
open MonoidalCategory

namespace Chain
attribute [local semireducible] SimplexCategory.Hom

variable {P Q : Shape} {K L : SSet.{u}} {X Y : Cubes.{u}} {n : ℕ}
  {d : SimplexCategoryᵒᵖ}

abbrev Column (X : Cubes.{u}) (d : SimplexCategoryᵒᵖ) :=
  horizontalColumn (restrict.obj X) d

abbrev Match (X : Cubes.{u}) (n : ℕ) := matchingObject (restrict.obj X) n

abbrev leg {f : Miss P n} (z : Image f) : P ⟶ simplex z.m := z.factor

def read (v : (∂Δ[n] : SSet.{u}) ⟶ Column X d) (f : Miss P n) : (X.obj (op P)).obj d :=
  (X.map (leg (image f)).op).app d (v.app _ (image f).boundary)

theorem read_natural (v : (∂Δ[n] : SSet.{u}) ⟶ Column X d) (f : Miss P n) (k : Q ⟶ P) :
    read v (pull f k) = (X.map k.op).app d (read v f) := by
  let z := image f
  let y := image (pull f k)
  obtain ⟨t,ht,qt⟩ := z.refine_image k y
  have e : (∂Δ[n] : SSet.{u}).map t.op z.boundary = y.boundary := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    exact ht
  have a := ConcreteCategory.congr_hom (v.naturality t.op) z.boundary
  change v.app _ ((∂Δ[n] : SSet.{u}).map t.op z.boundary) =
    (X.map (Shape.incl.map t).op).app d (v.app _ z.boundary) at a
  rw [e] at a
  change (X.map (leg y).op).app d (v.app _ y.boundary) =
    (X.map k.op).app d ((X.map (leg z).op).app d (v.app _ z.boundary))
  rw [a]
  have b : X.map (Shape.incl.map t).op ≫ X.map (leg y).op = X.map (leg z).op ≫ X.map k.op := by
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun u => X.map u.op) qt
  exact ConcreteCategory.congr_hom (NatTrans.congr_app b d) _

def evaluate (a : K ⟶ Match X n) : sieve n ⊗ constant.obj K ⟶ X where
  app P :=
    { app := fun d => ↾fun x => read (a.app d x.2) x.1.down
      naturality := by
        intro d e i
        apply ConcreteCategory.hom_ext
        rintro ⟨f,y⟩
        have h : a.app e (K.map i y) = (Match X n).map i (a.app d y) :=
          ConcreteCategory.congr_hom (a.naturality i) y
        change read (a.app e (K.map i y)) f.down = (X.obj P).map i (read (a.app d y) f.down)
        rw [h]
        exact ConcreteCategory.congr_hom ((X.map (leg (image f.down)).op).naturality i)
          ((a.app d y).app _ (image f.down).boundary) }
  naturality := by
    intro P Q i
    ext d x
    exact read_natural (a.app d x.2) x.1.down i.unop

theorem pre (i : K ⟶ L) (a : L ⟶ Match X n) :
    evaluate (i ≫ a) = sieve n ◁ constant.map i ≫ evaluate a := rfl

theorem post (a : K ⟶ Match X n) (p : X ⟶ Y) :
    evaluate (a ≫ horizontalWeightedLimitMap (restrict.map p) ∂Δ[n]) = evaluate a ≫ p := by
  ext P d x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality
    (leg (image x.1.down)).op) d) ((a.app d x.2).app _ (image x.1.down).boundary)).symm

def fromSimplex {m : SimplexCategory} (t : (∂Δ[n] : SSet.{u}).obj (op m)) :
    Miss (.chain m) n :=
  ⟨SSet.stdSimplex.asOrderHom t.val,t.property⟩

theorem read_simplex (v : (∂Δ[n] : SSet.{u}) ⟶ Column X d) {m : SimplexCategory}
    (t : (∂Δ[n] : SSet.{u}).obj (op m)) : read v (fromSimplex t) = v.app _ t := by
  let z := image (fromSimplex t)
  let l : m ⟶ ⦋z.m⦌ := SimplexCategory.mkHom z.factor
  have e : (∂Δ[n] : SSet.{u}).map l.op z.boundary = t := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    exact funext z.eq
  have h := ConcreteCategory.congr_hom (v.naturality l.op) z.boundary
  change v.app _ ((∂Δ[n] : SSet.{u}).map l.op z.boundary) = _ at h
  rw [e] at h
  exact h.symm

private theorem atPoint {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x :=
  ConcreteCategory.congr_hom h x

theorem injective {a b : K ⟶ Match X n} (h : evaluate a = evaluate b) : a = b := by
  ext d y
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro t
  have e : read (a.app d y) (fromSimplex t) = read (b.app d y) (fromSimplex t) :=
    atPoint (NatTrans.congr_app (NatTrans.congr_app h
    (op (Shape.chain m.unop))) d) (ULift.up.{u} (fromSimplex t),y)
  exact (read_simplex (a.app d y) t).symm.trans (e.trans (read_simplex (b.app d y) t))

end Chain
end RSTT.Triangulated
