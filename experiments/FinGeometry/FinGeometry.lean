import FinGeometry.Lift
import ClassifyingDiagram.FinStar
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The inert-active factorization system on the actual pointed functions of
the skeleton. The proof uses the set of inputs surviving the map to the target. -/

namespace RSTT.ClassifyingDiagram.FinGeometry
open RSTT.Simplicial.Transfer.FinStar
noncomputable section

variable {n m k l : ℕ}

/-- No non-basepoint input is discarded. -/
def Active (f : Based n m) := ∀ x, f.act x = 0 → x = 0
/-- Every non-basepoint output has exactly one input. -/
def Inert (f : Based n m) := ∀ y, y ≠ 0 → ∃! x, f.act x = y

theorem Active.comp {f : Based n m} {g : Based m k} (hf : Active f) (hg : Active g) :
    Active (f.seq g) := fun x h => hf x (hg _ h)

theorem Inert.comp {f : Based n m} {g : Based m k} (hf : Inert f) (hg : Inert g) :
    Inert (f.seq g) := by
  intro z hz
  obtain ⟨y,v,w⟩ := hg z hz
  obtain ⟨x,a,b⟩ := hf y (fun h => hz (v.symm.trans (h ▸ g.fixed)))
  exact ⟨x, (congrArg g.act a).trans v, fun i h => b _ (w _ h)⟩

theorem Inert.onto {f : Based n m} (hf : Inert f) : Function.Surjective f.act := by
  intro y
  by_cases h : y = 0
  · exact ⟨0,f.fixed.trans h.symm⟩
  · exact (hf y h).exists

theorem Inert.cancel {f : Based n m} (hf : Inert f) {a b : Based m k}
    (h : f.seq a = f.seq b) : a = b := by
  apply Based.ext
  intro y
  obtain ⟨x,rfl⟩ := hf.onto y
  exact congrArg (fun t => t.act x) h

def Orthogonal (f : Based n m) (g : Based k l) : Prop :=
  ∀ (u : Based n k) (v : Based m l), f.seq v = u.seq g →
    ∃! d : Based m k, f.seq d = u ∧ d.seq g = v

theorem orthogonal {f : Based n m} {g : Based k l} (hf : Inert f) (hg : Active g) :
    Orthogonal f g := by
  intro u v h
  have comm (i : V n) : v.act (f.act i) = g.act (u.act i) :=
    congrArg (fun t => t.act i) h
  have same {x y : V n} (e : f.act x = f.act y) : u.act x = u.act y := by
    by_cases a : f.act y = 0
    · have hx : u.act x = 0 := hg _ (by rw [← comm,e,a,v.fixed])
      have hy : u.act y = 0 := hg _ (by rw [← comm,a,v.fixed])
      exact hx.trans hy.symm
    · exact congrArg u.act ((hf (f.act y) a).unique e rfl)
  choose s hs using hf.onto
  let d : Based m k := ⟨fun y => u.act (s y), (same ((hs 0).trans f.fixed.symm)).trans u.fixed⟩
  have r : f.seq d = u := Based.ext fun i => same (hs (f.act i))
  refine ⟨d, ⟨r, ?_⟩, fun c hc => hf.cancel (hc.1.trans r.symm)⟩
  apply hf.cancel
  rw [← Based.assoc, r, h]

abbrev Live (f : Based n m) := { i : V n // f.act i ≠ 0 }
abbrev width (f : Based n m) := Fintype.card (Live f)
def names (f : Based n m) := Fintype.equivFin (Live f)

def discard (f : Based n m) : Based n (width f) where
  act i := if h : f.act i = 0 then 0 else ((names f) ⟨i,h⟩).succ
  fixed := by simp [f.fixed]

def assemble (f : Based n m) : Based (width f) m where
  act := Fin.cases 0 (fun j => f.act (((names f).symm j).val))
  fixed := rfl

theorem discard_at (f : Based n m) (i : V n) (h : f.act i ≠ 0) :
    (discard f).act i = ((names f) ⟨i,h⟩).succ := by simp [discard,h]

theorem inert (f : Based n m) : Inert (discard f) := by
  intro y
  induction y using Fin.cases with
  | zero => exact fun h => False.elim (h rfl)
  | succ j =>
    intro _
    let z := (names f).symm j
    refine ⟨z.val, ?_, ?_⟩
    · change (discard f).act z.val = j.succ
      rw [discard_at f z.val z.property]
      simp [z]
    · intro i h
      by_cases w : f.act i = 0
      · simp [discard,w] at h
        exact False.elim (Fin.succ_ne_zero j h.symm)
      · rw [discard_at f i w] at h
        have r := (names f).eq_symm_apply.mpr (Fin.succ_injective _ h)
        exact congrArg Subtype.val r

theorem active (f : Based n m) : Active (assemble f) := by
  intro i
  induction i using Fin.cases with
  | zero => exact fun _ => rfl
  | succ j =>
    intro h
    apply False.elim
    apply ((names f).symm j).property
    simpa [assemble] using h

/-- Discard all inputs sent to the basepoint, then assemble the surviving inputs. -/
theorem factor (f : Based n m) : (discard f).seq (assemble f) = f := by
  apply Based.ext
  intro i
  change (assemble f).act ((discard f).act i) = _
  by_cases h : f.act i = 0
  · simp [discard,h,(assemble f).fixed]
  · rw [discard_at f i h]
    simp [assemble]

/-- Characterization of inert maps by the unique left lifting property. -/
theorem inert_iff (f : Based n m) :
    Inert f ↔ ∀ {k l} (g : Based k l), Active g → Orthogonal f g := by
  refine ⟨fun hf _ _ _ hg => orthogonal hf hg, ?_⟩
  intro h y hy
  obtain ⟨d,⟨a,b⟩,_⟩ := h _ (active f) (discard f) (.id _) (factor f).symm
  have hd : d.act y ≠ 0 := by
    intro e
    apply hy
    have v : (assemble f).act (d.act y) = y := congrArg (fun t => t.act y) b
    rw [← v,e,(assemble f).fixed]
  obtain ⟨x,ex⟩ := (inert f).onto (d.act y)
  have recov : f.act x = y := by
    calc
      f.act x = (assemble f).act ((discard f).act x) := congrArg (fun t => t.act x) (factor f).symm
      _ = (assemble f).act (d.act y) := congrArg _ ex
      _ = y := congrArg (fun t => t.act y) b
  refine ⟨x,recov,fun z hz => (inert f _ hd).unique ?_ ex⟩
  rw [← a]
  exact congrArg d.act hz

/-- Characterization of active maps by the unique right lifting property. -/
theorem active_iff (f : Based n m) :
    Active f ↔ ∀ {k l} (g : Based k l), Inert g → Orthogonal g f := by
  refine ⟨fun hf _ _ _ hg => orthogonal hg hf, ?_⟩
  intro h x hx
  obtain ⟨d,⟨a,_⟩,_⟩ := h _ (inert f) (.id _) (assemble f) (factor f)
  have v : d.act ((discard f).act x) = x := congrArg (fun t => t.act x) a
  rw [← v]
  simp [discard,hx,d.fixed]

end

/-! A groupoid-valued coefficient. A pointed map collects the
labels in each nonzero fiber, adding labels with repetition. -/
noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

variable {A : Type} [AddCommGroup A] {n m k : ℕ}
abbrev Labels (A : Type) (n : ℕ) := Fin n → A

def push (f : Based n m) (x : Labels A n) : Labels A m :=
  fun j => ∑ i, if f.act i.succ = j.succ then x i else 0

theorem push_id (x : Labels A n) : push (.id n) x = x := by
  funext j
  simp [push,Based.id]

theorem push_seq (f : Based n m) (g : Based m k) (x : Labels A n) :
    push (f.seq g) x = push g (push f x) := by
  funext j
  unfold push
  simp only [Based.seq, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  suffices aux : ∀ t : Fin (m+1), (if g.act t = j.succ then x i else 0) =
      ∑ a : Fin m, if g.act a.succ = j.succ then if t = a.succ then x i else 0 else 0 from
    aux (f.act i.succ)
  intro t
  cases t using Fin.cases with
  | zero => simp [g.fixed,fun i : Fin m => Ne.symm i.succ_ne_zero,Ne.symm j.succ_ne_zero]
  | succ b =>
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ h
      simp [Ne.symm h]
    · simp

theorem push_add (f : Based n m) (x y : Labels A n) :
    push f (x + y) = push f x + push f y := by
  funext j
  simp only [push, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

abbrev Autom (A : Type) (n : ℕ) := Multiplicative (Labels A n)
abbrev Deloop (A : Type) (n : ℕ) := SingleObj (Autom A n)

def action (A : Type) [AddCommGroup A] (f : Based n m) : Autom A n →* Autom A m where
  toFun x := Multiplicative.ofAdd (push f x.toAdd)
  map_one' := by
    change push f (0 : Labels A n) = 0
    funext j
    simp [push]
  map_mul' x y := push_add f x.toAdd y.toAdd

/-- A pointed map acts by fiberwise addition on the automorphisms of a single object. -/
def coefficients (A : Type) [AddCommGroup A] : Pointed.Size ⥤ Grpd.{0,0} where
  obj s := Grpd.of (Deloop A s.count)
  map f := SingleObj.mapHom _ _ (action A f)
  map_id s := by
    have h : action A (.id s.count) = MonoidHom.id _ :=
      MonoidHom.ext fun x => push_id x.toAdd
    exact congrArg (SingleObj.mapHom _ _) h
  map_comp {s t v} f g := by
    have h : action A (Based.seq f g) = (action A g).comp (action A f) :=
      MonoidHom.ext fun x => push_seq f g x.toAdd
    exact congrArg (SingleObj.mapHom _ _) h

abbrev forget (A : Type) [AddCommGroup A] :=
  Grothendieck.forget (coefficients A ⋙ Grpd.forgetToCat)

theorem left (A : Type) [AddCommGroup A] :
    LeanFormalizations.CompleteSegalSpaces.IsReedyLeftFibration (onFunctor (forget A)) :=
  groupoids (coefficients A)

end

/-! Coordinate projections, addition, and a nontrivial action on loops. -/
noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

variable {A : Type} [AddCommGroup A] {n m : ℕ}

def projection (i : Fin n) : Based n 1 where
  act a := if a = i.succ then 1 else 0
  fixed := by simp [Ne.symm i.succ_ne_zero]

theorem projection_inert (i : Fin n) : Inert (projection i) := by
  intro t ht
  have h : t = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) t ht
  subst t
  refine ⟨i.succ, by simp [projection], ?_⟩
  intro x hx
  by_contra h
  simp [projection,h] at hx

theorem projection_action (i : Fin n) (x : Labels A n) :
    push (projection i) x 0 = x i := by
  simp [push,projection]

/-- Any inert arrow takes each output coordinate from its unique input. -/
theorem inert_action {f : Based n m} (h : Inert f) {i : Fin n} {j : Fin m}
    (e : f.act i.succ = j.succ) (x : Labels A n) : push f x j = x i := by
  unfold push
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro a _ r
    have w : f.act a.succ ≠ j.succ := fun k =>
      r (Fin.succ_injective n ((h j.succ j.succ_ne_zero).unique k e))
    simp [w]
  · simp

/-- The product map induced by the n inert projections, including arity zero. -/
def coordinates (A : Type) [AddCommGroup A] (n : ℕ) :
    Labels A n ≃+ (Fin n → Labels A 1) where
  toFun x i := push (projection i) x
  invFun y i := y i 0
  left_inv x := funext fun i => projection_action i x
  right_inv y := by
    funext i j
    have h : j = 0 := by omega
    subst j
    apply projection_action
  map_add' x y := funext fun i => push_add _ _ _

theorem fold_active : Active fold := by
  intro i
  fin_cases i <;> decide

theorem first_inert : Inert rho₁ := projection_inert (0 : Fin 2)
theorem second_inert : Inert rho₂ := projection_inert (1 : Fin 2)

theorem fold_action (x : Labels A 2) : push fold x 0 = x 0 + x 1 := by
  unfold push
  rw [Fin.sum_univ_two]
  rfl

theorem swap_inert : Inert swap := by
  intro j hj
  fin_cases j
  · exact False.elim (hj rfl)
  · exact ⟨2,rfl,fun i => by fin_cases i <;> decide⟩
  · exact ⟨1,rfl,fun i => by fin_cases i <;> decide⟩

theorem swap_action (x : Labels A 2) : push swap x 0 = x 1 ∧ push swap x 1 = x 0 :=
  ⟨inert_action swap_inert rfl x,inert_action swap_inert rfl x⟩

def generator : Labels (ZMod 2) 2 := fun i => if i = 0 then 1 else 0

theorem moved : push swap generator ≠ generator := by
  intro h
  have k := (swap_action generator).1.symm.trans (congrFun h 0)
  exact (by decide : generator 1 ≠ generator 0) k

end

/-! The action on the strict fibers, also after passing to homotopy categories. -/
noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable (A : Type) [AddCommGroup A] {n m : ℕ}

abbrev coefMap (f : Based n m) : Deloop A n ⥤ Deloop A m :=
  (coefficients A).map (show (⟨n⟩ : Pointed.Size) ⟶ ⟨m⟩ from f)

abbrev star (n : ℕ) := SingleObj.star (Autom A n)

theorem loop_action (f : Based n m) (x : Labels A n) :
    (coefMap A f).map (show star A n ⟶ star A n from Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (push f x) := rfl

theorem evaluation (s : Pointed.Size) :
    (MorphismProperty.monomorphisms SSet).rlp (Groups.read (coefficients A) s) :=
  Groups.yoneda _ _

theorem transport (f : Based n m) :
    Groups.transport (coefficients A) (show (⟨n⟩ : Pointed.Size) ⟶ ⟨m⟩ from f) ≫
      (diagram (Groups.total (coefficients A))).map (Transport.side 1).op =
    nerveMap (coefMap A f) ≫ Groups.enter (coefficients A) ⟨m⟩ :=
  Groups.ends _ _

/-- A section of evaluation detects a nonidentity endomorphism in the mapping space. -/
theorem loop : Higher.hasLoop (Groups.sections (coefficients (ZMod 2)) ⟨2⟩) :=
  Groups.mappingLoop _ _ (x := star (ZMod 2) 2)
    (g := Multiplicative.ofAdd (push swap generator)) (h := Multiplicative.ofAdd generator)
    (fun h => moved (congrArg Multiplicative.toAdd h))

/-- The transposition moves an automorphism. Commutativity rules out conjugacy. -/
theorem noNatural : IsEmpty (coefMap (ZMod 2) swap ⟶ 𝟭 _) := by
  constructor
  intro α
  let x := star (ZMod 2) 2
  let u : Autom (ZMod 2) 2 := α.app x
  have h : u * Multiplicative.ofAdd (push swap generator) =
      Multiplicative.ofAdd generator * u :=
    α.naturality (show x ⟶ x from Multiplicative.ofAdd generator)
  rw [mul_comm _ u] at h
  exact moved (congrArg Multiplicative.toAdd (mul_left_cancel h))

/-- Even a natural transformation to the identity on the homotopy category is impossible. -/
theorem noNaturalOnHo :
    IsEmpty ((SSet.hoFunctor.map (nerveMap (coefMap (ZMod 2) swap))).toFunctor ⟶ 𝟭 _) := by
  constructor
  intro α
  let C := Cat.of (Deloop (ZMod 2) 2)
  let f : C ⟶ C := (coefMap (ZMod 2) swap).toCatHom
  let H := SSet.hoFunctor.map (nerveMap (coefMap (ZMod 2) swap))
  let u := nerveFunctorCompHoFunctorIso.app C
  have h : H ≫ u.hom = u.hom ≫ f := nerveFunctorCompHoFunctorIso.hom.naturality f
  have p : u.inv ≫ H ≫ u.hom = f := by rw [h, Iso.inv_hom_id_assoc]
  have β : (u.inv ≫ H ≫ u.hom).toFunctor ⟶ (u.inv ≫ u.hom).toFunctor :=
    CategoryTheory.Functor.whiskerLeft u.inv.toFunctor
      (CategoryTheory.Functor.whiskerRight α u.hom.toFunctor)
  rw [p,u.inv_hom_id] at β
  exact noNatural.false β

end
end RSTT.ClassifyingDiagram.FinGeometry
