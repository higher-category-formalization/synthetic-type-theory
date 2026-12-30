import DirectedInverse.Cut

/-!
# Extension over an initial segment and a vertical boundary

For the zero region of an interval coordinate, the horizontal interval
deformation from the clipping operator to the identity preserves the
zero region and the vertical boundary. The relative lifting property
of A.29 supplies strict fillers.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {m n k l : ℕ} {E B : Double.{u}} {p : Hom E B}

def region (t : Hom (rectangle m n) intervalObject) : Double where
  level k l := {z : (rectangle m n).level k l //
    t.app z = constAt 0 ∨ misses z.2}
  pull a b z := ⟨(rectangle m n).pull a b z.val, z.property.imp
    (fun e => by rw [t.nat,e]; rfl) (fun h => misses_comp h b)⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def forget (t : Hom (rectangle m n) intervalObject) : Hom (region t) (rectangle m n) :=
  ⟨fun z => z.val, fun _ _ _ => rfl⟩

variable {t : Hom (rectangle m n) intervalObject} {r : Fin (m+1)}

theorem thin (h : time t 0 = 0) {z : (rectangle m n).level k l}
    (e : ∀ i, (show Arrow k m from z.1) i = 0) : t.app z = constAt 0 := by
  exact (time_at t z.1 z.2).trans (Arrow.ext fun i =>
    (congrArg (time t).fn (e i)).trans h)

def subset (h : time t 0 = 0) : Hom (face m n) (region t) :=
  ⟨fun z => ⟨z.val,z.property.imp_left (thin h)⟩,fun _ _ _ => rfl⟩

def subsetCut (t : Hom (rectangle m n) intervalObject) : Hom (cut t) (region t) :=
  ⟨fun z => ⟨z.val,.inl z.property⟩,fun _ _ _ => rfl⟩

def preserves (h : ∀ i, time t i = 0 ↔ i ≤ r) :
    Hom (prod (region t) intervalObject) (region t) where
  app z := ⟨(move r z.1.val.1 z.2,z.1.val.2),z.1.property.imp_left (fun e => by
    rw [fixed h _ _ e]; exact e)⟩
  nat _ _ _ := rfl

section Amalgamate
variable (b : Hom (face m n) E) (a : Hom (cut t) E)

def glueAt (z : (region t).level k l) : E.level k l :=
  open Classical in
  if h : t.app z.val = constAt 0 then a.app ⟨z.val,h⟩
  else b.app ⟨z.val,.inr (z.property.resolve_left h)⟩

theorem glue_cut (z : (region t).level k l) (h : t.app z.val = constAt 0) :
    glueAt b a z = a.app ⟨z.val,h⟩ := by rw [glueAt,dite_eq_left h]

variable (ok : b.comp (incl (t.comp (faceMap m n))) = a.comp (change t (faceMap m n)))
include ok

theorem glue_face (z : (region t).level k l) (h : (∀ i, (show Arrow k m from z.val.1) i = 0) ∨ misses z.val.2) :
    glueAt b a z = b.app ⟨z.val,h⟩ := by
  by_cases e : t.app z.val = constAt 0
  · rw [glue_cut b a z e]
    exact (Hom.at ok ⟨⟨z.val,h⟩,e⟩).symm
  · rw [glueAt,dite_eq_right e]

def merge (ok : b.comp (incl (t.comp (faceMap m n))) = a.comp (change t (faceMap m n))) :
    Hom (region t) E where
  app := glueAt b a
  nat i j z := by
    rcases z.property with e|e
    · rw [glue_cut b a z e,glue_cut _ _ _ (show t.app ((rectangle m n).pull i j z.val)
        = constAt 0 by rw [t.nat,e]; rfl)]
      exact a.nat i j ⟨z.val,e⟩
    · rw [glue_face b a ok z (.inr e),glue_face _ _ ok _ (.inr (misses_comp e j))]
      exact b.nat i j ⟨z.val,.inr e⟩

theorem merge_over (g : Hom (rectangle m n) B)
    (hb : p.comp b = g.comp (faceMap m n)) (ha : p.comp a = g.comp (incl t)) :
    p.comp (merge b a ok) = g.comp (forget t) := by
  apply Hom.ext
  intro k l z
  change p.app (glueAt b a z) = _
  rcases z.property with h|h
  · rw [glue_cut b a z h]; exact Hom.at ha ⟨z.val,h⟩
  · rw [glue_face b a ok z (.inr h)]; exact Hom.at hb ⟨z.val,.inr h⟩

end Amalgamate

theorem region_lift (hp : tests.Pass p) (hr : ∀ i, time t i = 0 ↔ i ≤ r) :
    Lifts (forget t) p := by
  intro a b e
  let j := forget t
  let f := b.comp (motion r n)
  let s := a.comp ((subsetCut t).comp (retract hr))
  have hs : p.comp s = f.comp (pinAt _ 0) :=
    congrArg (fun z => Hom.comp z ((subsetCut t).comp (retract hr))) e
  let g := a.comp (preserves hr)
  have hg : p.comp g = f.comp (over j intervalObject) :=
    congrArg (fun z => Hom.comp z (preserves hr)) e
  obtain ⟨z,hz,ez⟩ := forward (i := j) (fun _ _ _ _ k => Subtype.ext k)
    hp f s hs g hg rfl
  exact ⟨z,ez,hz⟩

theorem face_fill (hp : tests.Pass p)
    (b : Hom (face m n) E) (a : Hom (cut t) E)
    (g : Hom (rectangle m n) B)
    (hb : p.comp b = g.comp (faceMap m n)) (ha : p.comp a = g.comp (incl t))
    (ok : b.comp (incl (t.comp (faceMap m n))) = a.comp (change t (faceMap m n))) :
    ∃ z : Hom (rectangle m n) E, z.comp (faceMap m n) = b ∧ p.comp z = g ∧
      z.comp (incl t) = a := by
  by_cases h : time t 0 = 0
  · obtain ⟨r,hr⟩ := limit _ h
    obtain ⟨z,e,d⟩ := region_lift hp hr _ _ (merge_over b a ok g hb ha)
    exact ⟨z,(congrArg (fun x => Hom.comp x (subset h)) e).trans
      (Hom.ext fun y => glue_face b a ok _ y.property),d,
      (congrArg (fun x => Hom.comp x (subsetCut t)) e).trans
        (Hom.ext fun y => glue_cut b a _ y.property)⟩
  obtain ⟨z,e,d⟩ := hp (Sum.inr (m,n)) b g hb
  refine ⟨z,e,d,Hom.ext ?_⟩
  intro k l y
  have s := (time_at t y.val.1 y.val.2).symm.trans y.property
  exact (h (le_antisymm (((time t).mono (Fin.zero_le ((show Arrow k m from y.val.1) 0))).trans
    (congrArg (fun q : Arrow k 1 => q 0) s).le) (Fin.zero_le _))).elim

end
end RSTT.Simplicial.DirectedUniverse.Inverse
