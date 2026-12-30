import OpenReedy.Environment

/-!
# Reindexing the split term operations on tagged elements

At a dependent product or sum the two encodings of the parameter map
agree by name_pull. A reindexed section keeps its map and uses this
equation for its fiber proof. The term comparisons take place in Elem.
-/
namespace RSTT.Simplicial.Split.Open.Naturality
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X W : Double.{u}}

section Products

variable (T : FamilyAt X) (Z : FamilyAt T.total)

def piPull (f : (T.pi Z).Value) (g : Hom W X) :
    ((T.pull g).pi (Z.pull (lift T.d.p T.name g))).Value :=
  ⟨f.map.comp g, (congrArg (fun a => Hom.comp a g) f.lies).trans (name_pull Z.name g).symm⟩

def sigmaPull (z : (T.sigma Z).Value) (g : Hom W X) :
    ((T.pull g).sigma (Z.pull (lift T.d.p T.name g))).Value :=
  ⟨z.map.comp g, (congrArg (fun a => Hom.comp a g) z.lies).trans (name_pull Z.name g).symm⟩

theorem pi_elem (f : (T.pi Z).Value) (g : Hom W X) :
    ((T.pi Z).elem f).pull g =
      ((T.pull g).pi (Z.pull (lift T.d.p T.name g))).elem (piPull T Z f g) := rfl

theorem sigma_elem (z : (T.sigma Z).Value) (g : Hom W X) :
    ((T.sigma Z).elem z).pull g =
      ((T.pull g).sigma (Z.pull (lift T.d.p T.name g))).elem (sigmaPull T Z z g) := rfl

theorem lam (s : Z.Value) (g : Hom W X) :
    ((T.pi Z).elem (Split.lam s)).pull g =
      ((T.pull g).pi (Z.pull (lift T.d.p T.name g))).elem
        (Split.lam (s.pull (lift T.d.p T.name g))) :=
  congrArg (Elem.mk (T.pi Z).tag) (lam_natural s g).symm

/-- Reopen a function at the generic variable. This is also the
calculation needed for substitution under an ordinary binder. -/
theorem applyAt_pull (f : (T.pi Z).Value) (g : Hom W X) :
    (applyAt Z.name f).pull (lift T.d.p T.name g) =
      applyAt (Z.pull (lift T.d.p T.name g)).name (piPull T Z f g) := by
  have e : piPull T Z f g =
      Split.lam (a := T.name.comp g)
        ((applyAt Z.name f).pull (lift T.d.p T.name g)) := by
    apply Sec.ext
    exact (congrArg (fun z => (Sec.map z).comp g) (piEta (b := Z.name) f).symm).trans
      (lam_natural (applyAt Z.name f) g).symm
  rw [e,piBeta]

theorem app (f : (T.pi Z).Value) (x : T.Value) (g : Hom W X) :
    ((Z.pull (graph x)).elem ((applyAt Z.name f).pull (graph x))).pull g =
      ((Z.pull (lift T.d.p T.name g)).pull (graph (x.pull g))).elem
        ((applyAt (Z.pull (lift T.d.p T.name g)).name (piPull T Z f g)).pull
          (graph (x.pull g))) := by
  rw [← applyAt_pull]
  rfl

theorem pair (x : T.Value) (y : (Z.pull (graph x)).Value) (g : Hom W X) :
    ((T.sigma Z).elem (tuple (b := Z.name) x y)).pull g =
      ((T.pull g).sigma (Z.pull (lift T.d.p T.name g))).elem
        (tuple (b := (Z.pull (lift T.d.p T.name g)).name) (x.pull g) (y.pull g)) :=
  congrArg (Elem.mk (T.sigma Z).tag) (tuple_natural (b := Z.name) x y g).symm

theorem fst (z : (T.sigma Z).Value) (g : Hom W X) :
    (T.elem (first (b := Z.name) z)).pull g =
      (T.pull g).elem
        (first (b := (Z.pull (lift T.d.p T.name g)).name) (sigmaPull T Z z g)) := rfl

theorem snd (z : (T.sigma Z).Value) (g : Hom W X) :
    ((Z.pull (graph (first (b := Z.name) z))).elem (second (b := Z.name) z)).pull g =
      ((Z.pull (lift T.d.p T.name g)).pull
        (graph (first (b := (Z.pull (lift T.d.p T.name g)).name) (sigmaPull T Z z g)))).elem
          (second (b := (Z.pull (lift T.d.p T.name g)).name) (sigmaPull T Z z g)) := rfl

end Products

section Identity

variable (v : Elem X)

theorem zero (g : Hom W X) : (zeroPath v).pull g = zeroPath (v.pull g) := rfl

theorem spoke_pull (g : Hom W X) :
    (spoke v).pull (lift v.d.p v.type.name g) = spoke (v.pull g) := rfl

theorem around_pull {n m : Nat} {B : Stage n} (e : Env B m X) (g : Hom W X) :
    (around e v).pull ((paths v.d).rebase v.point g) = around (e.pull g) (v.pull g) := by
  exact (Env.extend_pull (e.extend v.type) (spoke v) (lift v.type.d.p v.type.name g)).trans
    (congrArg (fun f => Env.extend f ((spoke v).pull (lift v.type.d.p v.type.name g)))
      (Env.extend_pull e v.type g))

variable (C : FamilyAt (spoke v).total)

theorem jResult_pull (g : Hom W X) :
    (jResult v C).pull g =
      jResult (v.pull g) (C.pull ((paths v.d).rebase v.point g)) := by
  unfold jResult
  rw [← Tagged.Ty.pi_pull,← Tagged.Ty.pi_pull]
  rfl

set_option maxHeartbeats 1000000 in
theorem elim (s : (C.pull ((paths v.d).origin v.point)).Value) (g : Hom W X) :
    ((jResult v C).elem (Paths.curried (a := v.point) (C := C.name) (basedJ v.d C.d) s)).pull g =
      (jResult (v.pull g) (C.pull ((paths v.d).rebase v.point g))).elem
        (Paths.curried (a := v.point.comp g) (C := C.name.comp ((paths v.d).rebase v.point g))
          (basedJ v.d C.d) (s.pull g)) :=
  congrArg (Elem.mk (jResult v C).tag)
    (Paths.curried_pull (a := v.point) (C := C.name) (basedJ v.d C.d) s g).symm

end Identity

section Shapes

variable {I : Cube sig} {φ ψ : Shape I} (i : Shape.Inclusion theory φ ψ)
  (T : FamilyAt (prod X (geo ψ))) (b : (T.pull (Families.base X (embed i))).Value)

def extPull (f : (Tagged.Ty.extension i T b).Value) (g : Hom W X) :
    (Tagged.Ty.extension i (T.pull (over g (geo ψ))) (b.pull (over g (geo φ)))).Value :=
  Extension.reindex (i := embed i) (p := T.d.p) (a := T.name) (b := b) f g

theorem ext_elem (f : (Tagged.Ty.extension i T b).Value) (g : Hom W X) :
    ((Tagged.Ty.extension i T b).elem f).pull g =
      (Tagged.Ty.extension i (T.pull (over g (geo ψ))) (b.pull (over g (geo φ)))).elem
        (extPull i T b f g) := rfl

theorem extLam (v : Extension.Body (i := embed i) (p := T.d.p) (a := T.name) b)
    (g : Hom W X) :
    ((Tagged.Ty.extension i T b).elem (Extension.abstractBody v)).pull g =
      (Tagged.Ty.extension i (T.pull (over g (geo ψ))) (b.pull (over g (geo φ)))).elem
        (Extension.abstractBody (v.pull g)) :=
  congrArg (Elem.mk (Tagged.Ty.extension i T b).tag) (curry_pre g v.sectionOn.map).symm

theorem eval (f : (Tagged.Ty.extension i T b).Value) (x : Hom X (geo ψ)) (g : Hom W X) :
    ((T.pull (Families.pair (.id _) x)).elem
      ((Extension.openBody (p := T.d.p) (i := embed i) (a := T.name) (b := b) f).sectionOn.pull
        (Families.pair (.id _) x))).pull g =
    ((T.pull (over g (geo ψ))).pull (Families.pair (.id _) (x.comp g))).elem
      ((Extension.openBody (p := T.d.p) (i := embed i) (a := T.name.comp (over g (geo ψ)))
        (b := b.pull (over g (geo φ))) (extPull i T b f g)).sectionOn.pull
          (Families.pair (.id _) (x.comp g))) := rfl

end Shapes

section Faces

variable {n m k l : Nat} {B : Stage n} {U : Stage k} {ρ : PSub sig n k}
  {e : Env B m X} {e' : Env U l W} {g : Hom W X}
  (d : BaseMap B U ρ) (h : ((Families.snd _ _).comp e.pts).comp g =
    (substitute d).comp ((Families.snd _ _).comp e'.pts))

include h in
theorem point_subst {I : Cube sig} {ψ : Shape I} {s : Point sig n}
    (hs : Typed B.cube s I) (t : Holds B (ψ.atPoint s)) :
    (point e.pts hs t).comp g = point e'.pts (hs.subst d.typed) (d.holdsAt t) := by
  unfold point
  rw [point_substitution d hs t]
  exact congrArg (coordinates hs t).comp h

include h in
theorem holdsAt (p : Tope sig n) {i j : Nat} (z : W.level i j)
    (u : HoldsAt e'.pts (p.subst ρ) z) : HoldsAt e.pts p (g.app z) := by
  have k : (e.pts.app (g.app z)).2.val = (chain i).pull (e'.pts.app z).2.val ρ :=
    congrArg Subtype.val (Hom.at h z)
  unfold HoldsAt
  rw [k]
  exact ((chain i).test_subst _ _ p).mp u

def faceMap (p : Tope sig n) :
    Hom (Geometry.face e'.pts (p.subst ρ)) (Geometry.face e.pts p) :=
  ⟨fun z => ⟨g.app z.val,holdsAt d h p z.val z.property⟩,
    fun i j z => Subtype.ext (g.nat i j z.val)⟩

theorem face_points {p : Tope sig n} (hp : Form B.cube p) :
    ((Families.snd _ _).comp (e.faceAt p).pts).comp (faceMap d h p) =
      (substitute (d.add hp)).comp ((Families.snd _ _).comp (e'.faceAt (p.subst ρ)).pts) :=
  Hom.ext fun z => Subtype.ext (by
    have k := congrArg Subtype.val (Hom.at h z.val)
    exact k)

variable {p q : Tope sig n} {E V : Double.{u}} {f : Hom E V} {a : Hom X V}

def branchPull (b : Branches e.pts p q f a) :
    Branches e'.pts (p.subst ρ) (q.subst ρ) f (a.comp g) where
  cover := d.holds b.cover
  left := b.left.pull (faceMap d h p)
  right := b.right.pull (faceMap d h q)
  agree z l r := b.agree (g.app z) (holdsAt d h p z l) (holdsAt d h q z r)

theorem glue (T : FamilyAt X) (b : Branches e.pts p q T.d.p T.name) :
    (T.elem b.glue).pull g = (T.pull g).elem (branchPull d h b).glue := by
  have k : b.glue.pull g = (branchPull d h b).glue :=
    (branchPull d h b).unique _
      (congrArg (fun s => Sec.pull s (faceMap d h p)) b.betaL)
      (congrArg (fun s => Sec.pull s (faceMap d h q)) b.betaR)
  exact congrArg (T.pull g).elem k

theorem void (w : Holds B .bot) (T : FamilyAt X) :
    (T.elem (abort w e.pts T.name)).pull g =
      (T.pull g).elem (abort (d.holds w) e'.pts (T.pull g).name) :=
  congrArg (T.pull g).elem (Geometry.empty (d.holds w) e'.pts
    ((abort w e.pts T.name).pull g) (abort (d.holds w) e'.pts (T.pull g).name))

end Faces

end
end RSTT.Simplicial.Split.Open.Naturality
