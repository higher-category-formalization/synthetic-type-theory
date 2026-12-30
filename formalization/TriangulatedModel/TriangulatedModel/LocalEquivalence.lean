import TriangulatedModel.MapExtension
import TriangulatedModel.IsEquiv

/-!
# Local extension to a large target

The target of the equivalence can have large fibers if it admits a
small model. Extend to the small model first. A relative mapping path
factorization then restores the target and the prescribed restriction
strictly, without requiring a small factorization of the large target.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Local
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] kanQuillenModelCategory

section
variable {B X Y A T : Cubes.{u}} {r : T ⟶ B} {w : Y ⟶ B} {v : T ⟶ Y}

theorem restore [Fibration r] [Fibration w] [WeakEquivalence v] (e : v ≫ w = r)
    (k : A ⟶ X) [Mono k] (g : A ⟶ T) (f : X ⟶ Y) [WeakEquivalence f]
    (a : k ≫ f = g ≫ v) :
    ∃ l : X ⟶ T, k ≫ l = g ∧ l ≫ r = f ≫ w ∧ WeakEquivalence l := by
  let d : Over.mk r ⟶ Over.mk w := Over.homMk v e
  have : Fibration (Over.mk r).hom := ‹Fibration r›
  have : Fibration (Over.mk w).hom := ‹Fibration w›
  have t := Fibers.arg_trivial d
  have wa : WeakEquivalence (Fibers.arg d) := (weakEquivalence_iff _).mpr t.2
  have ea : Fibers.enter d ≫ Fibers.arg d = 𝟙 _ := pullback.lift_fst _ _ _
  have : WeakEquivalence (Fibers.enter d) := weakEquivalence_of_postcomp_of_fac ea
  have : WeakEquivalence d.left := ‹WeakEquivalence v›
  have : WeakEquivalence (Fibers.project d) :=
    weakEquivalence_of_precomp_of_fac (Fibers.enter_project d)
  have := Fibers.project_fibration d
  have := (cof_iff k).mpr ‹Mono k›
  have s : CommSq (g ≫ Fibers.enter d) k (Fibers.project d) f :=
    ⟨by rw [Category.assoc,Fibers.enter_project d]; exact a.symm⟩
  have : WeakEquivalence s.lift := weakEquivalence_of_postcomp_of_fac s.fac_right
  refine ⟨s.lift ≫ Fibers.arg d,?_,?_,inferInstance⟩
  · rw [← Category.assoc,s.fac_left,Category.assoc,ea]; exact Category.comp_id _
  · change (_ ≫ _) ≫ (Over.mk r).hom = _
    rw [Category.assoc,Fibers.arg_project,← Category.assoc,s.fac_right]
    rfl

end

variable {P A B T H : Cubes.{u+1}}

def Model (r : T ⟶ B) : Prop :=
  ∃ (V : Cubes.{u+1}) (w : V ⟶ B) (v : T ⟶ V),
    v ≫ w = r ∧ Fibration w ∧ WeakEquivalence v ∧ CellSmall V

theorem extend (i : A ⟶ B) [Mono i] (p : P ⟶ A) [Fibration p]
    (r : T ⟶ B) [Fibration r] (a : H ⟶ A) (m : H ⟶ T)
    (s : IsPullback a m i r) (g : P ⟶ H) [WeakEquivalence g] (gp : g ≫ a = p)
    (hP : CellSmall P) (hA : CellSmall A) (hB : CellSmall B) (h : Model r) :
    ∃ (Q : Cubes.{u+1}) (k : P ⟶ Q) (l : Q ⟶ T), k ≫ l = g ≫ m ∧
      IsPullback p k i (l ≫ r) ∧ Fibration (l ≫ r) ∧ WeakEquivalence l ∧ CellSmall Q := by
  obtain ⟨V,w,v,e,fw,hv,hV⟩ := h
  let n := pullback.snd i w
  let b := pullback.fst i w
  let t := IsPullback.of_hasPullback i w
  let u := t.lift a (m ≫ v) (by rw [Category.assoc,e,s.w])
  have un : u ≫ n = m ≫ v := t.lift_snd _ _ _
  have ub : u ≫ b = a := t.lift_fst _ _ _
  have := Split.weak_after_base_change s.flip t.flip e un ub
  have c : (g ≫ u) ≫ b = p := by rw [Category.assoc,ub,gp]
  obtain ⟨Q,k,f,z,cut,fib,wf,hQ⟩ := small_equivalence_extension i p w b n t (g ≫ u)
    c hP hA hB hV
  have : Mono k := cut.mono_snd_of_mono
  obtain ⟨l,kl,lr,hl⟩ := restore e k (g ≫ m) f (by
    rw [z,Category.assoc,un,Category.assoc])
  exact ⟨Q,k,l,kl,by rw [lr]; exact cut,by rw [lr]; exact fib,hl,hQ⟩

theorem model_of_small {r : T ⟶ B} (p : P ⟶ B) (hP : CellSmall P) (hB : CellSmall B)
    (j : P ⟶ T) (hj : trivialCofibrations _ j) (e : j ≫ r = p) : Model r := by
  let x := reduce hP
  let y := reduce hB
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) (x.down y p)
  let w := upFunctor.map F.p ≫ y.iso.hom
  let g := x.iso.inv ≫ upFunctor.map F.i
  have := (up_fibration _).mpr ((fibration_iff _).mpr F.hp)
  have := (up_weak _).mpr ((weakEquivalence_iff _).mpr F.hi.2)
  have : Fibration w := inferInstanceAs (Fibration (upFunctor.map F.p ≫ y.iso.hom))
  have : WeakEquivalence g := inferInstanceAs (WeakEquivalence (x.iso.inv ≫ upFunctor.map F.i))
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ hj (mem_fibrations w)
  have s : CommSq g j w r := by
    constructor
    rw [e]
    unfold g w
    rw [Category.assoc,← Category.assoc (upFunctor.map F.i),← Functor.map_comp,F.fac,
      x.down_hom,Iso.inv_hom_id_assoc]
  have := (weakEquivalence_iff _).mpr hj.2
  exact ⟨_,w,s.lift,s.fac_right,inferInstance,weakEquivalence_of_precomp_of_fac s.fac_left,
    small_up _⟩

theorem models {E Y : Cubes.{u+1}} {p : E ⟶ Y} (hp : IsSmall p) (hf : RowFib p)
    (R : Split.Replacement (Over.mk p)) (x : B ⟶ Y) (hB : CellSmall B) :
    Model (pullback.fst x R.q.hom) := by
  let j := (Split.act R.i).app (Over.mk x)
  exact model_of_small (pullback.fst x p)
    (cells_of_small _ (small_pullback (IsPullback.of_hasPullback _ _).flip hp) hB)
    hB j.left (Split.trivial R.i _ hf (Split.row_q R)) (Split.act_first R.i _)

end RSTT.Triangulated.Universe.Local
