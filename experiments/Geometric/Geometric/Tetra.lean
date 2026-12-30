import Geometric.Comparison
import SimplicialModels.Diagrams
import Foundation.RSTT.Simplicial.Segal.Split.Horn

/-!
# Comparison with the coordinate formulas of RS 5.21

The arrows are defined by the ordinal retraction in all simplicial
degrees. Their coordinate laws identify them uniquely and include
the endpoints and all ties. They can be compared with an independent
interpretation of the branch syntax via the uniqueness theorems.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Weighted Simplex Double Families Segal

variable {m n : Nat} (k : Split.Side)

/-- The literal inclusion used by the two internal constructions. -/
def tetra : Retract (inclusion (hornInSimplex 3 k.index)) (inclusion k.inc) :=
  actual k.index (by cases k <;> decide) (by cases k <;> decide)

def cut : Hom (geo Split.box) (geo (simplex 3)) := horizontal (tetra k).cut

def diagonal : Hom (geo (simplex 3)) (geo Split.box) := horizontal (tetra k).diagonal

def rimCut : Hom (geo k.domain) (geo k.rim) := horizontal (tetra k).rimCut

def rimDiagonal : Hom (geo k.rim) (geo k.domain) := horizontal (tetra k).rimDiagonal

theorem cut_comm : (cut k).comp (embed k.inc) =
    (embed (hornInSimplex 3 k.index)).comp (rimCut k) :=
  Hom.ext fun z => (tetra k).cut_comm z

theorem diagonal_comm : (diagonal k).comp (embed (hornInSimplex 3 k.index)) =
    (embed k.inc).comp (rimDiagonal k) :=
  Hom.ext fun z => (tetra k).diagonal_comm z

theorem fixed : (cut k).comp (diagonal k) = .id _ :=
  Hom.ext fun z => (tetra k).fixed z

theorem rimFixed : (rimCut k).comp (rimDiagonal k) = .id _ :=
  Hom.ext fun z => (tetra k).rimFixed z

/-- The two entries of the second factor are t_j and t_{j+1}. -/
theorem diagonal_encode (a : Arrow m 3) :
    ((diagonal k).app (n := n) (encode a)).val =
      .pair (encode a).val (encode ((Clamp.classify k.index).comp a)).val := by
  change Interpretation.Val.pair (encode (decode (encode a))).val
    (encode ((Clamp.classify k.index).comp (decode (encode a)))).val = _
  rw [decode_encode]

abbrev join (a : Arrow m 3) (b : Arrow m 2) : (shape Split.box).level m :=
  (pairMap (Simplex.iso 3) (Simplex.iso 2)).app (a,b)

/-- This commuting equation retains the exact ordinal operation. -/
theorem cut_encode (a : Arrow m 3) (b : Arrow m 2) :
    (cut k).app (n := n) (join a b) = encode (Clamp.cut k.index a b) := by
  change encode (Clamp.cut k.index (decode (encode a)) (decode (encode b))) = _
  rw [decode_encode, decode_encode]

theorem pair_cases (q : (shape Split.box).level m) :
    ∃ a b, join (m := m) a b = q :=
  let i := pairIso (Simplex.iso 3) (Simplex.iso 2)
  ⟨(i.inv.app q).1, (i.inv.app q).2, i.right q⟩

theorem triple_cases (q : (shape (simplex 3)).level m) : ∃ a, encode a = q :=
  ⟨decode q, encode_decode q⟩

theorem join_val (a : Arrow m 3) (b : Arrow m 2) :
    (join a b).val = .pair (.pair (.pair (.atom (coord a 1)) (.atom (coord a 2)))
      (.atom (coord a 3))) (.pair (.atom (coord b 1)) (.atom (coord b 2))) := rfl

theorem cut_spec (q : (geo Split.box).level m n) {x y z s t : Fin (m+2)}
    (h : q.val = .pair (.pair (.pair (.atom x) (.atom y)) (.atom z))
      (.pair (.atom s) (.atom t))) :
    ((cut k).app q).val = .pair (.pair (.atom (if x.val ≤ s.val then s else x))
      (.atom (match k with | .omit1 => (if y.val ≤ t.val then y else t) | .omit2 => (if y.val ≤ s.val then s else y)))) (.atom (if z.val ≤ t.val then z else t)) := by
  obtain ⟨a, b, rfl⟩ := pair_cases q
  rw [join_val] at h
  cases h
  rw [cut_encode, triple_encode]
  cases k
  · rw [raise _ _ _ (by decide), lower _ _ _ (by decide) (by decide),
      lower _ _ _ (by decide) (by decide)]
    rfl
  · rw [raise _ _ _ (by decide), raise _ _ _ (by decide),
      lower _ _ _ (by decide) (by decide)]
    rfl

theorem diagonal_spec (q : (geo (simplex 3)).level m n) {x y z : Fin (m+2)}
    (h : q.val = .pair (.pair (.atom x) (.atom y)) (.atom z)) :
    ((diagonal k).app q).val = .pair q.val
      (match k with
       | .omit1 => .pair (.atom x) (.atom y)
       | .omit2 => .pair (.atom y) (.atom z)) := by
  obtain ⟨a,rfl⟩ := triple_cases q
  rw [triple_encode] at h
  cases h
  rw [diagonal_encode, pair_encode, class_first, class_second]
  cases k <;> rfl

theorem cut_unique (f : Hom (geo Split.box) (geo (simplex 3)))
    (e : ∀ {m n} (q : (geo Split.box).level m n) {x y z s t : Fin (m+2)},
      q.val = .pair (.pair (.pair (.atom x) (.atom y)) (.atom z)) (.pair (.atom s) (.atom t)) →
      (f.app q).val = .pair (.pair (.atom (if x.val ≤ s.val then s else x))
        (.atom (match k with | .omit1 => (if y.val ≤ t.val then y else t) | .omit2 => (if y.val ≤ s.val then s else y)))) (.atom (if z.val ≤ t.val then z else t))) :
    f = cut k := by
  apply Hom.ext
  intro m n q
  obtain ⟨a,b,rfl⟩ := pair_cases q
  exact Subtype.ext ((e _ (join_val a b)).trans (cut_spec k _ (join_val a b)).symm)

theorem diagonal_unique (f : Hom (geo (simplex 3)) (geo Split.box))
    (e : ∀ {m n} (q : (geo (simplex 3)).level m n) {x y z : Fin (m+2)},
      q.val = .pair (.pair (.atom x) (.atom y)) (.atom z) →
      (f.app q).val = .pair q.val
        (match k with
         | .omit1 => .pair (.atom x) (.atom y)
         | .omit2 => .pair (.atom y) (.atom z))) :
    f = diagonal k := by
  apply Hom.ext
  intro m n q
  obtain ⟨a,rfl⟩ := triple_cases q
  exact Subtype.ext ((e _ (triple_encode a)).trans (diagonal_spec k _ (triple_encode a)).symm)

private theorem cancel_embed {I : Cube sig} {K L : Shape I} (i : Shape.Inclusion theory K L)
    {U : Double} {f g : Hom U (geo K)} (e : (embed i).comp f = (embed i).comp g) : f = g :=
  Hom.ext fun z => by
    have v := congrArg Subtype.val (Hom.at e z)
    exact Subtype.ext v

theorem rimCut_unique (f : Hom (geo k.domain) (geo k.rim))
    (e : (cut k).comp (embed k.inc) = (embed (hornInSimplex 3 k.index)).comp f) :
    f = rimCut k :=
  cancel_embed _ (e.symm.trans (cut_comm k))

theorem rimDiagonal_unique (f : Hom (geo k.rim) (geo k.domain))
    (e : (diagonal k).comp (embed (hornInSimplex 3 k.index)) = (embed k.inc).comp f) :
    f = rimDiagonal k :=
  cancel_embed _ (e.symm.trans (diagonal_comm k))

end RSTT.Simplicial.Transfer.Geometric
