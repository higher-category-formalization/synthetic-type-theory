import DirectedTriangle.Internal

/-! Dependent products over a fixed fibrant diagram preserve left fibrations. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


namespace Constant

variable {E B W T K : Double.{u}} {p : Hom E B}

theorem slide {i : Hom T W} (hi : Mono (map i))
    (hp : tests.Pass p) (f : Hom (prod W intervalObject) B)
    (s : Hom W E) (hs : p.comp s = f.comp (pinAt W 0))
    (g : Hom (prod T intervalObject) E)
    (hg : p.comp g = f.comp (over i intervalObject))
    (e : g.comp (pinAt T 0) = s.comp i) :
    ∃ z : Hom W E, p.comp z = f.comp (pinAt W 1) ∧ z.comp i = g.comp (pinAt T 1) := by
  have h := (test_iff p).mp hp
  have l : Triv (a29 p) := (a29_test _ h.1).mpr h
  let b : Hom W (Inputs p) :=
    Sec.extend (curry f) ⟨s,hs.trans (at_curry f 0).symm⟩
  have k : (a29 p).comp (curry g) = b.comp i := by
    have d : (postAt intervalObject p).comp (curry g) = (curry f).comp i :=
      (congrArg curry hg).trans (curry_pre _ _)
    exact Hom.ext fun z => Subtype.ext
      (Prod.ext (Hom.at d z) (Hom.at ((at_curry g 0).trans e) z))
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at l
  obtain ⟨a,aa,ab⟩ := (lifting _ _).mpr (l _ hi) _ _ k
  refine ⟨(atEnd E 1).comp a,?_,
    (congrArg (atEnd E 1).comp aa).trans (at_curry g 1)⟩
  exact (congrArg (fun d => (atEnd B 1).comp ((Sec.drop _ _).comp d)) ab).trans
    (at_curry f 1)

section Slide
variable (m n : ℕ) (K : Double.{u})

abbrev X := prod (rectangle m n) K
abbrev Y := prod (face m n) K
abbrev i := Families.over (faceMap m n) K

def moveAux {k : ℕ} (a : Transfer.Arrow k m) (t : Transfer.Arrow k 1) :
    Transfer.Arrow k m :=
  ⟨fun j => if t j = 0 then 0 else a j, by
    intro x y e
    split
    · exact Fin.zero_le _
    rename_i hx
    rw [ite_eq_right (fun h => hx (le_antisymm ((t.mono e).trans h.le) (Fin.zero_le _)))]
    exact a.mono e⟩

def motion : Hom (prod (X m n K) intervalObject) (X m n K) where
  app z := ((moveAux m z.1.1.1 z.2,z.1.1.2),z.1.2)
  nat _ _ _ := rfl

def start : Hom (X m n K) (Y m n K) :=
  ⟨fun z => (⟨(constAt 0,z.1.2),.inl fun _ => rfl⟩,z.2),fun _ _ _ => rfl⟩

def preserve : Hom (prod (Y m n K) intervalObject) (Y m n K) where
  app z := (⟨(moveAux m z.1.1.val.1 z.2,z.1.1.val.2),
    z.1.1.property.imp_left (fun h j => by dsimp [moveAux]; split; rfl; exact h j)⟩,z.1.2)
  nat _ _ _ := rfl

theorem mono : Mono (map (i m n K)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro l
  apply (mono_iff_injective _).mpr
  intro x y e
  have h := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) h

theorem lifts (hp : tests.Pass p) : Lifts (i m n K) p := by
  intro a b h
  obtain ⟨z,hz,ez⟩ := slide (mono m n K) hp (b.comp (motion m n K))
    (a.comp (start m n K)) (congrArg (fun d => Hom.comp d (start m n K)) h)
    (a.comp (preserve m n K)) (congrArg (fun d => Hom.comp d (preserve m n K)) h) rfl
  exact ⟨z,ez,hz⟩

end Slide

section Product
variable {Γ : Double.{u}} {X : Double} (K : Double.{u}) (a : Hom X Γ)

/-- Pulling a fixed projection back still leaves a plain product. -/
def pull : Double.Equiv (prod X K) (Sec.context (fst Γ K) a) where
  hom := ⟨fun z => ⟨(z.1,(a.app z.1,z.2)),rfl⟩,
    fun i j z => Subtype.ext (Prod.ext rfl (Prod.ext (a.nat i j z.1) rfl))⟩
  inv := ⟨fun z => (z.val.1,z.val.2.2),fun _ _ _ => rfl⟩
  left _ := rfl
  right z := Subtype.ext (Prod.ext rfl (Prod.ext z.property.symm rfl))

variable {q : Hom E (prod Γ K)}

theorem product_left (hK : IsReedyFibrant (obj K)) (hq : tests.Pass q) :
    tests.Pass (dependent (fst Γ K) q) := by
  rintro (j|⟨m,n⟩)
  · exact (horns_iff _).mpr ((hornTest _).mpr
      (dependent_fib (Two.first_projection Γ hK) ((test_iff _).mp hq).1)) j
  · change Lifts (faceMap m n) _
    intro s t h
    let z : Sec (dependent (fst Γ K) q) (t.comp (faceMap m n)) := ⟨s,h⟩
    let x := pull K (t.comp (faceMap m n))
    let y := pull K t
    let d := (Sec.var (fst Γ K) t).map
    obtain ⟨l,w,e⟩ := lifts m n K hq ((untranspose z).map.comp x.hom) (d.comp y.hom)
      (congrArg (fun k => Hom.comp k x.hom) (untranspose z).lies)
    let v : Body q (fst Γ K) t :=
      ⟨l.comp y.inv,Hom.ext fun z => (Hom.at e (y.inv.app z)).trans (congrArg d.app (y.right z))⟩
    have k : v.pull (Split.lift (fst Γ K) t (faceMap m n)) = untranspose z :=
      Sec.ext (Hom.ext fun a => (Hom.at w (x.inv.app a)).trans
        (congrArg (untranspose z).map.app (x.right a)))
    exact ⟨(transpose v).map, congrArg Sec.map ((transpose_pull v _).symm.trans
      ((congrArg transpose k).trans (eta z))), (transpose v).lies⟩

theorem product_fibration (hK : IsReedyFibrant (obj K))
    (hq : IsReedyLeftFibration (map q)) :
    IsReedyLeftFibration (map (dependent (fst Γ K) q)) :=
  (test_iff _).mp (product_left K hK ((test_iff _).mpr hq))

def classify (hK : IsReedyFibrant (obj K)) (hq : tests.Pass q)
    (s : Presentation.{v} (fst Γ K)) (t : Presentation.{w} q) :
    Classification (dependent (fst Γ K) q) pointed.{max v w} :=
  tests.classify (Small.product s t) (product_left K hK hq)

end Product
end Constant

end
end RSTT.Simplicial.DirectedUniverse.Triangle
