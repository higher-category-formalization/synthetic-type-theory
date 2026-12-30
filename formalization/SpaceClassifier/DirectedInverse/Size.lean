import DirectedInverse.Collage

/-!
# Size of the weighted limit

On each simplex a target slot and compatible source slots indexed by
small restriction maps determine a point uniquely. The image of this
recording function belongs to the maximum of the two slot levels,
independently of the size of the parameter object.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {A B Γ : Double.{u}} {p : Hom A Γ} {q : Hom B Γ} {f : Hom A B}
  (S : Presentation.{v} p) (T : Presentation.{w} q) (e : q.comp f = p)
  {m n : ℕ} (z : (prod Γ intervalObject).level m n)

abbrev Record : Type (max v w) :=
  T.Slot z.1 × (∀ {k l} (i : Arrow k m) (j : Arrow l n),
    (show Arrow m 1 from z.2).comp i = constAt 0 → S.Slot (Γ.pull i j z.1))

abbrev Fiber (q : Hom B Γ) (f : Hom A B) (z : (prod Γ intervalObject).level m n) :=
  {x : Cell f m n // (display f q).app x = z}

def record (e : q.comp f = p) (x : Fiber q f z) : Record S T z :=
  ⟨T.write z.1 x.val.value (congrArg Prod.fst x.property),
    fun i j h => S.write (Γ.pull i j z.1) (x.val.source i j
      ((congrArg (fun s : Arrow m 1 => s.comp i) (congrArg Prod.snd x.property)).trans h))
      (by
        rw [← Hom.at e]
        simp only [Hom.comp,x.val.compat,q.nat]
        exact congrArg (Γ.pull i j) (congrArg Prod.fst x.property))⟩

theorem record_inj (e : q.comp f = p) : Function.Injective (record S T z e) := by
  intro x y h
  apply Subtype.ext
  have xt : x.val.t = z.2 := congrArg Prod.snd x.property
  have yt : y.val.t = z.2 := congrArg Prod.snd y.property
  apply Cell.ext (xt.trans yt.symm)
  · have w := congrArg (fun a : Record S T z => T.read z.1 a.1) h
    dsimp only [record] at w
    erw [T.read_write,T.read_write] at w
    exact w
  intro k l i j d d'
  have h0 : (show Arrow m 1 from z.2).comp i = constAt 0 :=
    (congrArg (fun s : Arrow m 1 => s.comp i) xt.symm).trans d
  have w := congrArg (fun a : Record S T z => S.read _ (a.2 i j h0)) h
  dsimp only [record] at w
  erw [S.read_write,S.read_write] at w
  exact w

def slots (e : q.comp f = p) : Presentation.{max v w} (display f q) where
  Slot z := Set.range (record S T z e)
  read _ x := x.property.choose.val
  over _ x := x.property.choose.property
  write z x h := ⟨_,⟨⟨x,h⟩,rfl⟩⟩
  read_write z x h := by
    let r : Set.range (record S T z e) := ⟨record S T z e ⟨x,h⟩,⟨⟨x,h⟩,rfl⟩⟩
    exact congrArg Subtype.val (record_inj S T z e (a₁ := r.property.choose)
      (a₂ := ⟨x,h⟩) r.property.choose_spec)
  inj := by
    intro m n z x y h
    have a : x.property.choose = y.property.choose := Subtype.ext h
    exact Subtype.ext (x.property.choose_spec.symm.trans
      ((congrArg (record S T z e) a).trans y.property.choose_spec))

end
end RSTT.Simplicial.DirectedUniverse.Inverse
