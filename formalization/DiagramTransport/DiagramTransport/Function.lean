import DiagramTransport.Sections
import DirectedTriangle.Composition

/-! Functions over two space codes with a simplicial parameter. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport DirectedUniverse.Inverse Families.Universe
namespace Real
variable {E F : Double.{u+1}} {B K L : SSet.{u+1}}

abbrev pointObject := Sec.context generic.{u} tests.inclusion
abbrev atBase (a : Hom (context B) E) (K : SSet.{u+1}) :
    Hom (context (B ⊗ K)) E :=
  a.comp (Families.fst (context B) (context K))

/-- The horizontal parameter acts in every degree of E. -/
def expressK (f : Hom (E.prod (context K)) F) :
    obj E ⊗ verticallyDiscrete.obj K ⟶ obj F where
  app m := {
    app n := TypeCat.ofHom (@f.app m.unop.len n.unop.len)
    naturality := by
      intro n n' j
      apply ConcreteCategory.hom_ext
      intro x
      refine Eq.trans ?_ (f.nat (.id _) (Reedy.read j.unop) x)
      exact congrArg (fun z => f.app (E.pull (.id _) (Reedy.read j.unop) x.1,z))
        (ConcreteCategory.congr_hom (K.map_id m).symm x.2) }
  naturality := by
    intro m m' i
    ext n x
    refine Eq.trans ?_ (f.nat (Reedy.read i.unop) (.id _) x)
    exact congrArg (fun z => f.app (E.pull (Reedy.read i.unop) (.id _) x.1,z))
      (congrArg (fun k => K.map k x.2) (write_read i).symm)

def extractK (f : obj E ⊗ verticallyDiscrete.obj K ⟶ obj F) :
    Hom (E.prod (context K)) F where
  app {m n} z := (f.app (op ⦋m⦌)).app (op ⦋n⦌) z
  nat := by
    intro i j m n b c z
    have h := (extract f).nat b c z
    refine Eq.trans ?_ h
    apply congrArg (fun t => (extract f).app t)
    exact Prod.ext (E.comp b (.id n) (.id i) c z.1).symm rfl

variable (a b : Hom (context B) Spaces.{u})

abbrev funEnds := Triangle.Based.endpoints.{u}
abbrev target (a b : Hom (context B) Spaces.{u}) := row (Families.pair a b)
abbrev functions := sectionSpace (rowZero.map (map funEnds)) (target a b)
abbrev bundle := obj (Inverse.total a)
abbrev dest := map (Inverse.proj a) ≫ map b

def arg (s : Hom (context (B ⊗ K)) Action.functions)
    (h : funEnds.comp s = atBase (Families.pair a b) K) :
    Hom ((Inverse.total a).prod (context K)) (Inverse.total (Inverse.src.comp s)) where
  app z := ⟨((z.1.val.1,z.2),z.1.val.2),
    z.1.property.trans (congrArg tests.inclusion.app (congrArg Prod.fst (Hom.at h (z.1.val.1,z.2))).symm)⟩
  nat _ _ _ := rfl

def value (s : Hom (context (B ⊗ K)) Action.functions)
    (h : funEnds.comp s = atBase (Families.pair a b) K) :
    Hom ((Inverse.total a).prod (context K)) pointObject :=
  (Inverse.decode _).tag.comp ((Inverse.read s).comp (arg a b s h))

def unpack (s : Hom (context (B ⊗ K)) Action.functions)
    (h : funEnds.comp s = atBase (Families.pair a b) K) :
    bundle a ⊗ verticallyDiscrete.obj K ⟶ obj pointObject :=
  expressK (value a b s h)

theorem unpack_over (s : Hom (context (B ⊗ K)) Action.functions)
    (h : funEnds.comp s = atBase (Families.pair a b) K) :
    unpack a b s h ≫ map pointed =
      CartesianMonoidalCategory.fst _ _ ≫ dest a b := by
  ext m n z
  exact congrArg Prod.snd (Hom.at h (z.1.val.1,z.2))

def encode (t : bundle a ⊗ verticallyDiscrete.obj K ⟶ obj pointObject)
    (ht : t ≫ map pointed = CartesianMonoidalCategory.fst _ _ ≫ dest a b) :
    Hom (context (B ⊗ K)) Action.functions :=
  let i : Hom (Inverse.total (atBase a K)) ((Inverse.total a).prod (context K)) :=
    ⟨fun z => (⟨(z.val.1.1,z.val.2),z.property⟩,z.val.1.2),fun _ _ _ => rfl⟩
  let m := (extractK t).comp i
  have e : pointed.comp m = (atBase b K).comp (Inverse.proj (atBase a K)) :=
    Hom.ext fun {r s} z => ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app ht (op ⦋r⦌)) (op ⦋s⦌)) (i.app z)
  let f : Hom (Inverse.total (atBase a K)) (Inverse.total (atBase b K)) :=
    Sec.extend (Inverse.proj _) ⟨Inverse.raw.comp m,
      Hom.ext fun z => (m.app z).property.trans (congrArg tests.inclusion.app (Hom.at e z))⟩
  Inverse.pack f rfl

theorem encode_ends (t : bundle a ⊗ verticallyDiscrete.obj K ⟶ obj pointObject)
    (ht : t ≫ map pointed = CartesianMonoidalCategory.fst _ _ ≫ dest a b) :
    funEnds.comp (encode a b t ht) = atBase (Families.pair a b) K := rfl

theorem decode_encode (t : bundle a ⊗ verticallyDiscrete.obj K ⟶ obj pointObject)
    (ht : t ≫ map pointed = CartesianMonoidalCategory.fst _ _ ≫ dest a b) :
    unpack a b (encode a b t ht) (encode_ends a b t ht) = t := by
  ext m n z
  apply Subtype.ext
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((unpack_over a b _ (encode_ends a b t ht)).trans ht.symm) m) n) z
  · unfold unpack expressK value encode
    dsimp only
    rw [Inverse.read_pack]
    rfl

theorem unpack_inj {s t : Hom (context (B ⊗ K)) Action.functions}
    {h : funEnds.comp s = atBase (Families.pair a b) K}
    {k : funEnds.comp t = atBase (Families.pair a b) K}
    (e : unpack a b s h = unpack a b t k) : s = t := by
  apply Inverse.fun_ext
  · exact congrArg (Families.fst _ _).comp (h.trans k.symm)
  · exact congrArg (Families.snd _ _).comp (h.trans k.symm)
  intro m n z x hx hy
  let w : (Inverse.total a).level m n :=
    ⟨(z.1,x),hx.trans (congrArg tests.inclusion.app (congrArg Prod.fst (Hom.at h z)))⟩
  have H := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app e (op ⦋m⦌)) (op ⦋n⦌)) (show (bundle a ⊗ verticallyDiscrete.obj K) _⦋m⦌ _⦋n⦌ from (w,z.2))
  exact congrArg (fun y : pointObject.level m n => y.val.2) H

abbrev lift (i : L ⟶ K) : Hom (context (B ⊗ L)) (context (B ⊗ K)) where
  app {m _n} z := (z.1,i.app (op ⦋m⦌) z.2)
  nat k _ z := Prod.ext rfl (ConcreteCategory.congr_hom (i.naturality (write k).op) z.2)

theorem unpack_pre (i : L ⟶ K) (s : Hom (context (B ⊗ K)) Action.functions)
    (h : funEnds.comp s = atBase (Families.pair a b) K) :
    unpack a b (s.comp (lift i)) (congrArg (fun f => Hom.comp f (lift i)) h) =
      bundle a ◁ verticallyDiscrete.map i ≫ unpack a b s h := by
  ext m n z
  rfl

def decodeFun (s : K ⟶ functions a b) := (liftRow (Sections.run s)).choose
theorem decodeFun_row (s : K ⟶ functions a b) :
    row (decodeFun a b s) = Sections.run s := (liftRow (Sections.run s)).choose_spec

theorem ends (s : K ⟶ functions a b) :
    funEnds.comp (decodeFun a b s) = atBase (Families.pair a b) K := by
  apply Transport.faithful
  exact (congrArg (· ≫ rowZero.map (map funEnds)) (decodeFun_row a b s)).trans (Sections.over s)

def act (s : K ⟶ functions a b) := unpack a b _ (ends a b s)

theorem act_pre (i : L ⟶ K) (s : K ⟶ functions a b) :
    act a b (i ≫ s) = bundle a ◁ verticallyDiscrete.map i ≫ act a b s := by
  have e : decodeFun a b (i ≫ s) = (decodeFun a b s).comp (lift i) := by
    apply Transport.faithful
    rw [decodeFun_row,Sections.pre,← decodeFun_row]
    rfl
  unfold act
  simpa only [e] using unpack_pre a b i _ (ends a b s)

theorem act_inj {s t : K ⟶ functions a b} (e : act a b s = act a b t) : s = t := by
  apply Sections.ext
  rw [← decodeFun_row,← decodeFun_row,unpack_inj a b e]

theorem act_surj (t : bundle a ⊗ verticallyDiscrete.obj K ⟶ obj pointObject)
    (ht : t ≫ map pointed = CartesianMonoidalCategory.fst _ _ ≫ dest a b) :
    ∃ s : K ⟶ functions a b, act a b s = t := by
  let x := encode a b t ht
  let s : K ⟶ functions a b := (sectionSpaceHomEquiv _ _ _).symm
    ⟨row x,congrArg row (encode_ends a b t ht)⟩
  have e : decodeFun a b s = x := by
    apply Transport.faithful
    rw [decodeFun_row, Sections.run]
    unfold s
    rw [Equiv.apply_symm_apply]
  refine ⟨s,?_⟩
  unfold act
  simpa only [e] using decode_encode a b t ht

abbrev proj := rowZero.map (map (Inverse.proj a))
abbrev sections := sectionSpace family (proj a ≫ row b)

def restrict : functions a b ⟶ sections a b :=
  (sectionSpaceHomEquiv _ _ _).symm
    ⟨rowZero.map (act a b (𝟙 _)), by
      rw [← rowZero.map_comp]
      exact congrArg rowZero.map (unpack_over a b _ (ends a b _))⟩

theorem apply_restrict (s : K ⟶ functions a b) :
    Sections.run (s ≫ restrict a b) = rowZero.map (act a b s) := by
  have r : Sections.run (restrict a b) = rowZero.map (act a b (𝟙 _)) := by
    rw [Sections.run,restrict,Equiv.apply_symm_apply]
  have z := act_pre a b s (𝟙 _)
  rw [Category.comp_id] at z
  rw [Sections.pre,r,z,rowZero.map_comp]
  rfl

end Real

end
end RSTT.Simplicial.DiagramTransport
