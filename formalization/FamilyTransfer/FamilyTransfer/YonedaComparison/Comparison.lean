import FamilyTransfer.YonedaComparison.Script

/-!
# A comparison independent of the previous Yoneda laws

The comparison maps are those of LiftsComparison. Reprove the necessary
equations on generators to avoid even a transitive dependence on existing
Yoneda inverse laws in the proof using scripts.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison.OnNerves.Diagram
open Families Families.Covariant Double Geometric
open NerveYoneda Family Families.LiftComparison Families.LiftComparison.Representable
open Families.LiftComparison.OrdinaryYoneda (Sections encode decode)

universe u v r
variable {C : Cat.{u,v}} {i : C.Obj} {F : Family.{u,v,r} C}

/-- Restrict the chosen universal lift at the identity arrow. -/
theorem atOrigin (i : C.Obj) :
    (toElements i).map.comp (Based.identity (pointAt i)).map = origin i := by
  let S := Elements.witness (represent i)
  let v := incoming i
  let j := pointAt i
  have e : (Based.universal j).pre (Based.identity j).map = Directed.refl j :=
    Directed.ext (Based.identity_line j)
  have h := S.pull (Based.universal j) (v.pull (Families.unique _)) (Based.identity j).map
  exact congrArg Sec.map (h.symm.trans
    ((congrArg (fun d : Directed j j => S.transport d v) e).trans (S.identity v)))

/-- The image of the generic arrow under the cone comparison is
the generic arrow again, by naturality of transport and shortening. -/
theorem image {A E : Double} {j : Hom Families.one A} {p : Hom E A}
    (s : Strict p) (S : Strict (Based.π j)) (v : Sec p j) (h : Sec (Based.π j) p)
    (b : h.map.comp v.map = (Based.identity j).map) :
    h.map.comp (Families.Covariant.Yoneda.extend s v).map = .id _ := by
  let g := DisplayMap.ofSection h
  let f := Based.universal j
  let k := Families.unique (Based.Object j)
  let w : Sec (Based.π j) (Based.π j) := ⟨.id _, rfl⟩
  have e : g.map v = Based.identity j := Sec.ext b
  have u : S.transport f ((Based.identity j).pull k) = w :=
    S.target ⟨Based.contraction j, Based.projection j⟩
  have t := DisplayMap.fiberwise h s S f (v.pull k)
  exact congrArg Sec.map (t.symm.trans
    ((congrArg (fun a => S.transport f (a.pull k)) e).trans u))

theorem generic (i : C.Obj) :
    (fromElements i).map.comp (toElements i).map = .id _ :=
  image (Elements.witness _) (Based.strict C.rs55Inverse _) (incoming i)
    (fromElements i) (Representable.source i)

/-- On the nerve side, restrict the chosen lift to the ordinary
cone. The action is left composition by the identity. -/
theorem onElements (i : C.Obj) :
    (toElements i).map.comp (fromElements i).map = .id _ := by
  have e : NerveYoneda.Yoneda.inverse (F := represent i) (Between.id i) =
      NatMap.id (represent i) := NatMap.ext fun _ f => Between.left f
  exact congrArg Sec.map ((OrdinaryYoneda.onCone (incoming i)).trans
    ((NerveYoneda.Yoneda.realized_inverse (F := represent i) (Between.id i)).symm.trans
      (congrArg realize e)))

theorem decode_encode (g : NatMap (represent i) F) : decode (encode g) = g :=
  (congrArg Family.read (show seq (fromElements i) (encode g) = realize g from
    Sec.ext (congrArg (realize g).map.comp (onElements i)))).trans (read_realize _)

theorem evaluation (g : NatMap (represent i) F) :
    Families.Covariant.Yoneda.evaluate (encode g) =
      atElement (F := F) Families.one (NerveYoneda.Yoneda.evaluation g) :=
  Sec.ext (congrArg (realize g).map.comp (atOrigin i))

theorem inverse (a : F.obj i) :
    encode (NerveYoneda.Yoneda.inverse (F := F) a) =
      Families.Covariant.Yoneda.extend (Elements.witness F)
        (atElement (F := F) Families.one a) := by
  unfold encode
  rw [NerveYoneda.Yoneda.realized_inverse, ← OrdinaryYoneda.onCone]
  have round (s : Sections i F) : seq (toElements i) (seq (fromElements i) s) = s :=
    Sec.ext (congrArg s.map.comp (generic i))
  exact round _

end RSTT.Simplicial.Transfer.YonedaComparison.OnNerves.Diagram
