import CubicalReflection.Comparison

/-! Dependent products of trivial Kan fibrations, computed by sections
over every substitution of a simplex. -/
open CategoryTheory Limits Opposite MorphismProperty
namespace TinyInterval.Derived.Dependent
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E A B X : SSet.{u}} (p : E ⟶ A) (g : A ⟶ B)

structure Data (d : SimplexCategoryᵒᵖ) where
  base : B.obj d
  term : ∀ {e} (i : d ⟶ e) (a : A.obj e), g.app e a = B.map i base → E.obj e
  over : ∀ {e} (i : d ⟶ e) (a : A.obj e) (h), p.app e (term i a h) = a
  natural : ∀ {e k} (i : d ⟶ e) (j : e ⟶ k) (a : A.obj e) (h h'),
    E.map j (term i a h) = term (i ≫ j) (A.map j a) h'

private theorem apply_eq {X Y : Type u} {a b : X ⟶ Y} (e : a = b) (x : X) :
    a x = b x := ConcreteCategory.congr_hom e x

namespace Data
variable {p g} {d e : SimplexCategoryᵒᵖ}

theorem ext {t s : Data p g d} (b : t.base = s.base)
    (a : ∀ {e} (i : d ⟶ e) x h k, t.term i x h = s.term i x k) : t = s := by
  cases t
  cases s
  simp only at b a
  subst_vars
  congr 1
  funext e i x h
  exact a i x h h

theorem same (x : Data p g d) {i j : d ⟶ e} (u : i = j) a h k :
    x.term i a h = x.term j a k := by subst j; rfl

def pull (i : d ⟶ e) (t : Data p g d) : Data p g e where
  base := B.map i t.base
  term j a h := t.term (i ≫ j) a (h.trans (apply_eq (B.map_comp i j).symm _))
  over _ _ _ := t.over _ _ _
  natural _ _ _ _ _ := t.natural _ _ _ _ _

end Data

def total : SSet.{u} where
  obj d := Data p g d
  map i := ↾Data.pull i
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Data.ext (apply_eq (B.map_id d) x.base) (fun i a _ _ => x.same (Category.id_comp i) a _ _)
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Data.ext (apply_eq (B.map_comp i j) x.base) (fun _ _ _ _ => rfl)

def project : total p g ⟶ B where
  app _ := ↾Data.base
  naturality _ _ _ := rfl

def input (b : X ⟶ B) : SSet.{u} where
  obj d := {t : X.obj d × A.obj d // g.app d t.2 = b.app d t.1}
  map {d e} i := ↾fun t => ⟨(X.map i t.val.1,A.map i t.val.2),
    (apply_eq (g.naturality i) _).trans ((congrArg (B.map i) t.property).trans
      (apply_eq (b.naturality i).symm _))⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Prod.ext (apply_eq (X.map_id d) _) (apply_eq (A.map_id d) _))
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Prod.ext (apply_eq (X.map_comp i j) _) (apply_eq (A.map_comp i j) _))

def arg (b : X ⟶ B) : input g b ⟶ A where
  app _ := ↾fun t => t.val.2
  naturality _ _ _ := rfl

def evaluate {b : X ⟶ B} (t : X ⟶ total p g) (e : t ≫ project p g = b) :
    input g b ⟶ E where
  app d := ↾fun x => (t.app d x.val.1).term (𝟙 _) x.val.2
    (x.property.trans ((apply_eq (NatTrans.congr_app e.symm d) _).trans
      (apply_eq (B.map_id _).symm _)))
  naturality := by
    intro d k i
    apply ConcreteCategory.hom_ext
    intro x
    have h : t.app k (X.map i x.val.1) = Data.pull i (t.app d x.val.1) :=
      apply_eq (t.naturality i) x.val.1
    have w {l r : Data p g k} (eq : l = r) (a : A.obj k) (v) (v') :
        l.term (𝟙 _) a v = r.term (𝟙 _) a v' := by subst r; rfl
    refine (w h (A.map i x.val.2) _ ?_).trans ?_
    · exact (apply_eq (g.naturality i) x.val.2).trans
        ((congrArg (B.map i) (x.property.trans (apply_eq (NatTrans.congr_app e.symm d) _))).trans
          (apply_eq (B.map_id _).symm _))
    · exact ((t.app d x.val.1).natural (𝟙 _) i x.val.2 _ _).symm

def pack {b : X ⟶ B} (f : input g b ⟶ E) (e : f ≫ p = arg g b) :
    X ⟶ total p g where
  app d := ↾fun x => {
    base := b.app d x
    term := fun {k} i a h =>
      f.app k ⟨(X.map i x,a),h.trans (apply_eq (b.naturality i).symm x)⟩
    over := fun _ _ _ => apply_eq (NatTrans.congr_app e _) _
    natural := by
      intro k l i j a h h'
      refine (apply_eq (f.naturality j).symm _).trans ?_
      exact congrArg (f.app l) (Subtype.ext (Prod.ext (apply_eq (X.map_comp i j).symm x) rfl)) }
  naturality := by
    intro d k i
    apply ConcreteCategory.hom_ext
    intro x
    apply Data.ext (apply_eq (b.naturality i) x)
    intro l j a h h'
    exact congrArg (f.app l) (Subtype.ext (Prod.ext (apply_eq (X.map_comp i j).symm x) rfl))


variable {Y : SSet.{u}}

def liftInput (i : X ⟶ Y) (b : Y ⟶ B) : input g (i ≫ b) ⟶ input g b where
  app d := ↾fun x => ⟨(i.app d x.val.1,x.val.2),x.property⟩
  naturality _ _ j := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Prod.ext (apply_eq (i.naturality j) _) rfl)

theorem liftInput_mono (i : X ⟶ Y) [Mono i] (b : Y ⟶ B) : Mono (liftInput g i b) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (mono_iff_injective _).mpr
  intro x y h
  apply Subtype.ext
  exact Prod.ext ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp inferInstance d)
    (congrArg (fun z => z.val.1) h)) (congrArg (fun z => z.val.2) h)

theorem pack_evaluate (i : X ⟶ Y) (b : Y ⟶ B) (t : X ⟶ total p g)
    (e : t ≫ project p g = i ≫ b) (a : input g b ⟶ E) (h : a ≫ p = arg g b)
    (k : liftInput g i b ≫ a = evaluate p g t e) : i ≫ pack p g a h = t := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Data.ext (apply_eq (NatTrans.congr_app e.symm d) x)
  intro l j y r s
  let w : (input g (i ≫ b)).obj l :=
    ⟨(X.map j x,y), s.trans
      ((congrArg (B.map j) (apply_eq (NatTrans.congr_app e d) x)).trans
        (apply_eq ((i ≫ b).naturality j).symm x))⟩
  have adj {u v : Data p g l} (m : u = v) (q q') :
      u.term (𝟙 _) y q = v.term (𝟙 _) y q' := by subst v; rfl
  refine Eq.trans ?_ ((apply_eq (NatTrans.congr_app k l) w).trans ?_)
  · exact congrArg (a.app l) (Subtype.ext (Prod.ext (apply_eq (i.naturality j).symm x) rfl))
  · have nat : t.app l (X.map j x) = Data.pull j (t.app d x) := apply_eq (t.naturality j) x
    refine (adj nat _ (s.trans (apply_eq (B.map_id _).symm _))).trans ?_
    exact (t.app d x).same (Category.comp_id j) y _ _

/-- Quantify over all requests with a prescribed parameter. Triviality is
preserved without a fibrancy assumption on the request projection g. -/
theorem trivial (hp : (monomorphisms SSet).rlp p) : (monomorphisms SSet).rlp (project p g) := by
  intro X Y i hi
  have : Mono i := hi
  constructor
  intro t b sq
  have := hp (liftInput g i b) (liftInput_mono g i b)
  let low : CommSq (evaluate p g t sq.w) (liftInput g i b) p (arg g b) := by
    constructor
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact (t.app d x.val.1).over _ _ _
  exact ⟨⟨⟨pack p g low.lift low.fac_right,
    pack_evaluate p g i b t sq.w _ _ low.fac_left,rfl⟩⟩⟩

end
end TinyInterval.Derived.Dependent
