import FamilyTransfer.FinStar.Core
import FamilyTransfer.LiftsComparison.Elements
import FamilyTransfer.NerveYoneda.Representable

/-!
# The underlying family of Fin_* and its representation

This adapter uses the ordinary-nerve comparison API. Every element, including
the basepoint, is represented by a map out of ⟨1⟩.
-/

namespace RSTT.Simplicial.Transfer.FinStar
open NerveYoneda NerveYoneda.Family Families Families.LiftComparison
variable {n m k : Nat}

def pack (f : Based n m) : Between C n m := ⟨⟨n,m,f⟩,rfl,rfl⟩

def unpack (f : Between C n m) : Based n m := by
  rcases f with ⟨f,rfl,rfl⟩
  exact f.map

theorem unpack_pack (f : Based n m) : unpack (pack f) = f := rfl

theorem pack_unpack (f : Between C n m) : pack (unpack f) = f := by
  rcases f with ⟨f,rfl,rfl⟩
  rfl

theorem pack_seq (f : Based n m) (g : Based m k) :
    (pack f).seq (pack g) = pack (f.seq g) := Between.ext (Mor.of_seq f g)

theorem unpack_seq (f : Between C n m) (g : Between C m k) :
    unpack (f.seq g) = (unpack f).seq (unpack g) := by
  have h := pack_seq (unpack f) (unpack g)
  rw [pack_unpack, pack_unpack] at h
  exact congrArg unpack h

def underlying : Family C where
  obj := V
  map f := (unpack f).act
  id _ _ := rfl
  seq f g a := congrArg (fun h => h.act a) (unpack_seq f g)

/-- Evaluation at the unique non-basepoint. -/
def readOne : NatMap (represent (C := C) 1) underlying where
  app _ h := (unpack h).act 1
  natural f h := congrArg (fun k => k.act 1) (unpack_seq h f).symm

def asName : NatMap underlying (represent (C := C) 1) where
  app _ x := pack (Based.name x)
  natural f x := by
    change (pack (Based.name x)).seq f = pack (Based.name ((unpack f).act x))
    erw [← Based.natural, ← pack_seq, pack_unpack]

theorem representable : readOne.seq asName = NatMap.id (represent (C := C) 1) := by
  apply NatMap.ext
  intro n f
  exact (congrArg pack (Based.name_read (unpack f))).trans (pack_unpack f)

theorem underlying_rep : asName.seq readOne = NatMap.id underlying :=
  NatMap.ext fun _ _ => rfl

theorem reads_id : readOne.app 1 (Between.id (C := C) 1) = (1 : V 1) := rfl

/-- The map on the total spaces over the nerve is also invertible. -/
theorem realizes_rep :
    (realize asName).map.comp (realize readOne).map = Double.Hom.id (represent (C := C) 1).total ∧
    (realize readOne).map.comp (realize asName).map = Double.Hom.id underlying.total := by
  constructor
  · rw [← realize_seq, representable, realize_id]
  · rw [← realize_seq, underlying_rep, realize_id]

abbrev covariant := Elements.witness underlying

abbrev totalSegal := Elements.segal underlying

/-- A lift in the category of elements above an arbitrary pointed function. -/
def liftMap (f : Based n m) (x : V n) :
    Maps (F := underlying) ⟨n,x⟩ ⟨m,f.act x⟩ :=
  Maps.lift (F := underlying) ⟨n,x⟩ (pack f)

theorem unique_target (f : Based n m) (x : V n) (y : V m)
    (g : Maps (F := underlying) ⟨n,x⟩ ⟨m,y⟩) (e : g.base = pack f) :
    y = f.act x := Maps.unique (F := underlying) (a := ⟨n,x⟩) (pack f) y g e

/-- The section of a reindexed simplex starts at the image along
the initial edge selected by the simplex operator. -/
theorem along {a b : Nat} (s : C.String a) (x : V (s.obj 0)) (j : Arrow b a) :
    Family.pull (F := underlying) j ⟨s,x⟩ =
      ⟨s.pull j, (unpack (edge s (Fin.zero_le (j 0)))).act x⟩ := rfl

end RSTT.Simplicial.Transfer.FinStar
