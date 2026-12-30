import TriangulatedModel.ThickReflection

/-! A monomorphism containing an intersection of finitely many
comparison loci is inverted by all strictly comparison-local
targets. This holds with arbitrary vertical parameters. -/

open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Cover
variable {W X Z : Spaces.{u}} (m : W ⟶ X)

def Injective := ∀ P d, Function.Injective ((m.app P).app d)

def Inverts (Z : Spaces.{u}) := Function.Bijective (fun g : X ⟶ Z => m ≫ g)

theorem inverts_of_iso [IsIso m] : Inverts m Z := by
  constructor
  · exact fun _ _ h => (cancel_epi _).mp h
  · exact fun h => ⟨inv m ≫ h, IsIso.hom_inv_id_assoc _ _⟩

def submap (i j : X ⟶ interval) : part (m ≫ i) (m ≫ j) ⟶ part i j where
  app P :=
    { app := fun d => ↾fun x => ⟨(m.app P).app d x.val,x.2⟩
      naturality := by
        intro d e a
        ext x
        apply Subtype.ext
        exact (ConcreteCategory.congr_hom ((m.app P).naturality a) x.val) }
  naturality := by
    intro P Q a
    ext d x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality a) d) x.val)

theorem submap_injective (h : Injective m) (i j : X ⟶ interval) : Injective (submap m i j) := by
  intro P d x y e
  exact Subtype.ext (h P d (congrArg Subtype.val e))

theorem cancel (hz : Local Z) (i j : X ⟶ interval) (h : Inverts (submap m i j) Z) :
    Inverts m Z := by
  have k : Inverts (incl (m ≫ i) (m ≫ j) ≫ m) Z := by
    exact (h.comp (hz i j))
  constructor
  · intro f g e
    apply k.injective
    change m ≫ f = m ≫ g at e
    change (incl (m ≫ i) (m ≫ j) ≫ m) ≫ f = (incl (m ≫ i) (m ≫ j) ≫ m) ≫ g
    rw [Category.assoc,Category.assoc,e]
  · intro g
    obtain ⟨f,a⟩ := k.surjective (incl (m ≫ i) (m ≫ j) ≫ g)
    refine ⟨f,(hz (m ≫ i) (m ≫ j)).injective ?_⟩
    exact a

variable {α : Type}

def Enough (us js : α → (X ⟶ interval)) (s : Finset α) :=
  ∀ P d (x : (X.obj P).obj d), (∀ k ∈ s, comparableAt (us k) (js k) P d x) →
    ∃ y, (m.app P).app d y = x

structure Rule where
  holds : MorphismProperty Spaces.{u}
  iso : ∀ ⦃W X⦄ (m : W ⟶ X), IsIso m → holds m
  extend : ∀ ⦃W X⦄ (m : W ⟶ X) (i j : X ⟶ interval), holds (submap m i j) → holds m

def strict (hz : Local Z) : Rule.{u} where
  holds _ _ g := Inverts g Z
  iso _ _ _ _h := inverts_of_iso _
  extend _ _ g i j := cancel g hz i j

theorem finite (r : Rule.{u}) (h : Injective m)
    (us js : α → (X ⟶ interval)) (s : Finset α)
    (e : Enough m us js s) : r.holds m := by
  classical
  induction s using Finset.induction_on generalizing X W with
  | empty =>
    have he (P d) : IsIso ((m.app P).app d) := (isIso_iff_bijective _).mpr
      ⟨h P d,fun x => e P d x (by simp)⟩
    have hl (P) : IsIso (m.app P) := NatIso.isIso_of_isIso_app _
    have : IsIso m := NatIso.isIso_of_isIso_app _
    exact r.iso m this
  | @insert a s _ ih =>
    let i := us a
    let j := js a
    apply r.extend m i j
    apply ih (submap m i j) (submap_injective m h i j)
      (fun k => incl i j ≫ us k) (fun k => incl i j ≫ js k)
    intro P d x hx
    have t : ∀ k ∈ insert a s, comparableAt (us k) (js k) P d x.val := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact x.2
      · exact hx k hk
    obtain ⟨y,hy⟩ := e P d x.val t
    have b : comparableAt (m ≫ i) (m ≫ j) P d y := by
      change comparableAt i j P d ((m.app P).app d y)
      rw [hy]
      exact x.2
    exact ⟨⟨y,b⟩,Subtype.ext hy⟩

end Cover
end
end RSTT.IntervalSite
