import TriangulatedModel.Cohesion

/-!
# Order reversal and normal forms for modalities

Reversal fixes the objects of the cube site and conjugates monotone maps
by the antitone involution of each shape. In the codiscrete case the
comparison with reversal permutes the vertex coordinates.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def complement : (P : Shape) → P.points → P.points
  | .chain _ => Fin.rev
  | .next P => fun x => (complement P x.1, x.2.rev)

theorem complement_involutive (P : Shape) : Function.Involutive (complement P) := by
  induction P with
  | chain d => exact Fin.rev_rev
  | next P ih =>
    rintro ⟨x,y⟩
    exact Prod.ext (ih x) (Fin.rev_rev y)

theorem complement_antitone (P : Shape) : Antitone (complement P) := by
  induction P with
  | chain d => exact fun _ _ h => Fin.rev_le_rev.mpr h
  | next P ih => exact fun _ _ h => ⟨ih h.1, Fin.rev_le_rev.mpr h.2⟩

def dual {P Q : Shape} (f : P ⟶ Q) : P ⟶ Q :=
  let g : P.points →o Q.points := f
  show P.points →o Q.points from
    ⟨fun x => complement Q (g (complement P x)),
      fun _ _ h => complement_antitone Q (g.monotone (complement_antitone P h))⟩

theorem dual_dual {P Q : Shape} (f : P ⟶ Q) : dual (dual f) = f := by
  apply OrderHom.ext
  funext x
  let g : P.points →o Q.points := f
  change complement Q (complement Q (g (complement P (complement P x)))) = _
  rw [complement_involutive P x, complement_involutive Q]

def reverse : Shape ⥤ Shape where
  obj := id
  map := dual
  map_id P := by
    apply OrderHom.ext
    funext x
    exact complement_involutive P x
  map_comp {P Q R} f g := by
    apply OrderHom.ext
    funext x
    let a : P.points →o Q.points := f
    let b : Q.points →o R.points := g
    change complement R (b (a (complement P x))) =
      complement R (b (complement Q (complement Q (a (complement P x)))))
    rw [complement_involutive Q]

abbrev opposite : Cubes.{u} ⥤ Cubes.{u} :=
  (Functor.whiskeringLeft _ _ _).obj reverse.op

def doubleOpposite (X : Cubes.{u}) : (opposite ⋙ opposite).obj X ≅ X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro P Q i
    exact (Category.comp_id _).trans
      ((congrArg X.map (congrArg Quiver.Hom.op (dual_dual i.unop))).trans
        (Category.id_comp _).symm))

def oppositeEquivalence : Cubes.{u} ≌ Cubes.{u} where
  functor := opposite
  inverse := opposite
  unitIso := NatIso.ofComponents (fun X => (doubleOpposite X).symm)
    (by intro X Y f; ext P : 2; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents doubleOpposite
    (by intro X Y f; ext P : 2; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by ext P : 2; exact Category.id_comp _

def oppositeSelf : opposite.{u} ⊣ opposite := oppositeEquivalence.toAdjunction

private def switch (K : SSet.{u}) (P : Shape) : atVertices K P ⟶ atVertices K P where
  app _ := ↾fun w x => w (dual x)
  naturality := by intros; rfl

private def switchIso (K : SSet.{u}) (P : Shape) : atVertices K P ≅ atVertices K P where
  hom := switch K P
  inv := switch K P
  hom_inv_id := by
    ext d w
    funext x
    exact congrArg w (dual_dual x)
  inv_hom_id := by
    ext d w
    funext x
    exact congrArg w (dual_dual x)

def oppositeCodiscrete : codiscrete.{u} ⋙ opposite ≅ codiscrete :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun P => switchIso K P.unop) (by
    intro P Q i
    ext d w
    funext x
    change w (dual x ≫ dual i.unop) = w (dual (x ≫ i.unop))
    exact congrArg w (reverse.map_comp x i.unop).symm)) (by intros; rfl)

private def vertexIso (K : SSet.{u}) : (codiscrete ⋙ point).obj K ≅ K where
  hom :=
    { app := fun _ => ↾fun w => w (𝟙 star)
      naturality := by intros; rfl }
  inv :=
    { app := fun _ => ↾fun x _ => x
      naturality := by intros; rfl }
  hom_inv_id := by
    ext d w
    funext a
    exact congrArg w (terminal_point (𝟙 star) a)
  inv_hom_id := rfl

def pointCodiscreteIso : codiscrete.{u} ⋙ point ≅ 𝟭 _ :=
  NatIso.ofComponents vertexIso (by intros; rfl)

def flatFlat : discrete.{u} ⋙ discrete ≅ discrete := Iso.refl _
def sharpFlat : discrete.{u} ⋙ sharp ≅ sharp := Iso.refl _
def flatOp : opposite.{u} ⋙ discrete ≅ discrete := Iso.refl _
def sharpOp : opposite.{u} ⋙ sharp ≅ sharp := Iso.refl _
def opFlat : discrete.{u} ⋙ opposite ≅ discrete := Iso.refl _
def opSharp : sharp.{u} ⋙ opposite ≅ sharp :=
  Functor.isoWhiskerLeft point oppositeCodiscrete
def flatSharp : sharp.{u} ⋙ discrete ≅ discrete :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft point pointCodiscreteIso) constant
def sharpSharp : sharp.{u} ⋙ sharp ≅ sharp :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft point pointCodiscreteIso) codiscrete

def flatToOp : discrete.{u} ⟶ opposite := Functor.whiskerLeft opposite counit
def opToSharp : opposite.{u} ⟶ sharp := Functor.whiskerLeft opposite unit

theorem compare : flatToOp.{u} ≫ opToSharp = counit ≫ unit := by
  ext X P d v
  funext a
  let q : star ⟶ star := dual a ≫ collapse P.unop
  let r : star ⟶ star := a ≫ collapse P.unop
  have h : X.map (collapse P.unop).op ≫ X.map (dual a).op =
      X.map (collapse P.unop).op ≫ X.map a.op :=
    (X.map_comp _ _).symm.trans
      ((congrArg X.map (congrArg Quiver.Hom.op (terminal_point q r))).trans (X.map_comp _ _))
  change (X.map ((reverse.map (collapse P.unop))).op ≫ X.map (dual a).op).app d v =
    (X.map (collapse P.unop).op ≫ X.map a.op).app d v
  rw [terminal_point (reverse.map (collapse P.unop)) (collapse P.unop), h]
  rfl

end RSTT.Triangulated
