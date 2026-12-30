import Diagrams.Split.Dependent

/-!
# Parameters for families over a display

The classifying object for B over Γ.A depends on the display of A and
the base of B. It is independent of Γ. These names are also used for
motives and the base case of path induction.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u
variable {B E U F X W : Double.{u}} {p : Hom E B} {q : Hom F U}
  {a : Hom X B} {b : Hom (Sec.context p a) U}

abbrev Params (p : Hom E B) (U : Double.{u}) := sections p (fst E U)
abbrev proj (p : Hom E B) (U : Double.{u}) := dependent p (fst E U)
abbrev points (p : Hom E B) (U : Double.{u}) := Sec.context p (proj p U)
abbrev axis (p : Hom E B) (U : Double.{u}) := Sec.drop p (proj p U)

def encode (b : Hom (Sec.context p a) U) : Sec (proj p U) a :=
  transpose ⟨pair (Sec.var p a).map b, rfl⟩

def decode (c : Sec (proj p U) a) : Hom (Sec.context p a) U :=
  (snd E U).comp (untranspose c).map

theorem decode_encode (b : Hom (Sec.context p a) U) : decode (encode b) = b := by
  unfold decode encode
  rw [beta]
  rfl

theorem encode_decode (c : Sec (proj p U) a) : encode (decode c) = c := by
  apply Eq.trans _ (eta c)
  apply congrArg transpose
  apply Sec.ext; apply Hom.ext
  intro m n z
  exact Prod.ext (Hom.at (untranspose c).lies z).symm rfl

theorem name_pull (b : Hom (Sec.context p a) U) (g : Hom W X) :
    (encode (a := a.comp g) (b.comp (lift p a g))).map = (encode b).map.comp g :=
  congrArg Sec.map (transpose_pull (q := fst E U) ⟨pair (Sec.var p a).map b,rfl⟩ g)

/-- Evaluate the universal family name. -/
def ev (p : Hom E B) (U : Double.{u}) : Hom (points p U) U :=
  decode ⟨.id _,rfl⟩

/-- The two maps of pullback domains used for Beck–Chevalley. -/
def toGeneric (b : Hom (Sec.context p a) U) : Hom (Sec.context p a) (points p U) :=
  Sec.extend ((encode b).map.comp (Sec.drop p a))
    ⟨(Sec.var p a).map, (Sec.var p a).lies⟩

theorem compute (b : Hom (Sec.context p a) U) : (ev p U).comp (toGeneric b) = b :=
  decode_encode b

abbrev domain (b : Hom (Sec.context p a) U) := Sec.context (axis p U) (encode b).map

def pack (b : Hom (Sec.context p a) U) : Hom (Sec.context p a) (domain b) :=
  Sec.extend (Sec.drop p a) ⟨toGeneric b,rfl⟩

def unpack (b : Hom (Sec.context p a) U) : Hom (domain b) (Sec.context p a) :=
  Sec.extend (Sec.drop _ _) ⟨(Sec.var p (proj p U)).map.comp (Sec.var _ _).map,by
    apply Hom.ext; intro m n z
    exact z.val.2.property.trans (congrArg (proj p U).app z.property)⟩

theorem unpack_pack (b : Hom (Sec.context p a) U) : (unpack b).comp (pack b) = .id _ := rfl

theorem pack_unpack (b : Hom (Sec.context p a) U) : (pack b).comp (unpack b) = .id _ := by
  apply Hom.ext; intro m n z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property.symm rfl)))

abbrev inner (p : Hom E B) (q : Hom F U) := Sec.drop q (ev p U)
abbrev function (p : Hom E B) (q : Hom F U) := dependent (axis p U) (inner p q)
abbrev sum (p : Hom E B) (q : Hom F U) := (axis p U).comp (inner p q)

def toBody (s : Sec q b) : Body (inner p q) (axis p U) (encode b).map :=
  ⟨Sec.extend (Sec.var _ _).map ⟨s.map.comp (unpack b),by
    have e : q.comp s.map = (ev p U).comp (toGeneric b) := s.lies.trans (compute b).symm
    refine (congrArg (fun t => Hom.comp t (unpack b)) e).trans ?_
    exact congrArg (fun t => (ev p U).comp ((Sec.var _ _).map.comp t)) (pack_unpack b)⟩, rfl⟩

def fromBody (b : Hom (Sec.context p a) U)
    (s : Body (inner p q) (axis p U) (encode b).map) : Sec q b :=
  ⟨(Sec.var q (ev p U)).map.comp (s.map.comp (pack b)),by
    apply Hom.ext; intro m n z
    exact (s.map.app ((pack b).app z)).property.trans
      ((congrArg (ev p U).app (Hom.at s.lies _)).trans (Hom.at (compute b) _))⟩

def lam (s : Sec q b) : Sec (function p q) (encode b).map := transpose (toBody s)

def applyAt (b : Hom (Sec.context p a) U)
    (s : Sec (function p q) (encode b).map) : Sec q b :=
  fromBody b (untranspose s)

theorem piBeta (s : Sec q b) : applyAt b (lam s) = s := by
  unfold applyAt lam
  rw [beta]
  rfl

theorem piEta (s : Sec (function p q) (encode b).map) : lam (applyAt b s) = s := by
  apply Eq.trans _ (eta s)
  apply congrArg transpose
  apply Sec.ext; apply Hom.ext; intro m n z
  exact Subtype.ext (Prod.ext (Hom.at (untranspose s).lies z).symm
    (congrArg (fun k => ((untranspose s).map.app k).val.2) (Hom.at (pack_unpack b) z)))

theorem lam_natural (s : Sec q b) (g : Hom W X) :
    (lam (a := a.comp g) (s.pull (lift p a g))).map = (lam s).map.comp g := by
  have h := name_pull b g
  apply Hom.ext; intro m n x
  apply Cell.ext (Hom.at h x)
  intro k l i j y h₁ h₂
  apply Subtype.ext
  exact Prod.ext rfl (congrArg s.map.app (Subtype.ext (Prod.ext (g.nat i j x) rfl)))

end RSTT.Simplicial.Split
