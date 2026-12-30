import UniverseExtension.Substitution

/-!
A motive in the telescope of *coded* identity proofs. Transport the
chosen generic J from the vertical path display using the classification
at the second binder. Both base computation and simultaneous substitution
hold as equalities of terms.
-/
namespace RSTT.Simplicial.UniverseExtension.Codes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
noncomputable section
set_option maxHeartbeats 350000
variable {X W E B : Double.{u+1}} {p : Hom E B}

namespace Change
variable (F : Classification p d) (a : Hom X B)

def pack : Hom (Sec.context p a) (Extend (F.name.comp a)) :=
  Sec.extend (Sec.drop _ _) (F.encode (Sec.var _ _))

def unpack : Hom (Extend (F.name.comp a)) (Sec.context p a) :=
  Sec.extend (Sec.drop _ _) (F.decode (a := a.comp (Sec.drop _ _)) (Sec.var _ _))

theorem unpack_pack : (unpack F a).comp (pack F a) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (F.ext _ _
    ((F.over _ _ _).trans z.property.symm) (F.tagged _ _ _)))

theorem pack_unpack : (pack F a).comp (unpack F a) = .id _ :=
  Hom.ext fun _ => Subtype.ext (Prod.ext rfl (F.tagged _ _ _))

theorem pack_pull (g : Hom W X) :
    (pack F a).comp (lift p a g) =
      (lift d (F.name.comp a) g).comp (pack F (a.comp g)) := rfl

theorem unpack_pull (g : Hom W X) :
    (unpack F a).comp (lift d (F.name.comp a) g) =
      (lift p a g).comp (unpack F (a.comp g)) := rfl

end Change

abbrev Q := Vertical.paths d.{u}
abbrev Points := Sec.context generic.{u} horns.inclusion

def refl {b : Code X} (s : Term b) : Term (identity s s) :=
  idClass.encode (a := Split.endpoints s s)
    ⟨Q.r.comp s.map,congrArg (fun f => Hom.comp f s.map) Q.factors⟩

theorem refl_pull {b : Code X} (s : Term b) (g : Hom W X) :
    refl (s.pull g) = (refl s).pull g := rfl

def solution : Q.Solution d.{u} :=
  (Vertical.valid genericReedy).solution genericReedy

section
variable {P : Paths d.{u}} (F : Classification P.q d) (a : Hom X Points.{u})

abbrev identityFamily := F.name.comp (Paths.ends (p := d) a)
abbrev Telescope := Extend (identityFamily F a)
abbrev into := Change.pack F (Paths.ends (p := d) a)
abbrev out := Change.unpack F (Paths.ends (p := d) a)
def origin := (into F a).comp (P.origin a)
def rebase (g : Hom W X) : Hom (Telescope F (a.comp g)) (Telescope F a) :=
  lift d (identityFamily F a) (lift d (d.comp a) g)

theorem origin_pull (g : Hom W X) :
    (rebase F a g).comp (origin F (a.comp g)) = (origin F a).comp g := rfl

variable (j : P.Solution d) (C : Code (Telescope F a)) (z : Term (C.comp (origin F a)))

def raw : Term (C.comp (into F a)) :=
  Paths.induction j (a := a) (C := C.comp (into F a)) z

def eliminate : Term C :=
  ⟨(raw F a j C z).map.comp (out F a),
    (congrArg (fun f => Hom.comp f (out F a)) (raw F a j C z).lies).trans
      (congrArg C.comp (Change.pack_unpack F (Paths.ends (p := d) a)))⟩

theorem beta : (eliminate F a j C z).pull (origin F a) = z := by
  have e : (out F a).comp (origin F a) = P.origin a :=
    congrArg (fun f => Hom.comp f (P.origin a))
      (Change.unpack_pack F (Paths.ends (p := d) a))
  exact Sec.ext ((congrArg (raw F a j C z).map.comp e).trans (congrArg Sec.map
    (Paths.induction_beta j (a := a) (C := C.comp (into F a)) z)))

theorem eliminate_pull (g : Hom W X) :
    eliminate F (a.comp g) j (C.comp (rebase F a g)) (z.pull g) =
      (eliminate F a j C z).pull (rebase F a g) := by
  have e := Paths.induction_pull j (a := a) (C := C.comp (into F a)) z g
  exact Sec.ext (congrArg (fun t => t.map.comp (out F (a.comp g))) e)

def curried : Term (pi (a := d.comp a) (pi (a := identityFamily F a) C)) :=
  lam (a := d.comp a) (lam (a := identityFamily F a) (eliminate F a j C z))

theorem curried_beta : (applyAt (applyAt (curried F a j C z))).pull (origin F a) = z := by
  unfold curried
  rw [pi_beta,pi_beta,beta]

theorem curried_pull (g : Hom W X) :
    (curried F (a.comp g) j (C.comp (rebase F a g)) (z.pull g)).map =
      (curried F a j C z).map.comp g := by
  unfold curried
  rw [eliminate_pull]
  exact (lam_congr _ _ (pi_pull C (lift d (d.comp a) g))
    (lam_pull (eliminate F a j C z) (lift d (d.comp a) g))).trans
      (lam_pull (lam (eliminate F a j C z)) g)

end

def basedJ (a : Hom X Points.{u}) (C : Code (Telescope (P := Q) idClass a))
    (z : Term (C.comp (origin idClass a))) :
    Term (pi (a := d.comp a) (pi (a := identityFamily (P := Q) idClass a) C)) :=
  curried (P := Q) idClass a solution C z

end
end RSTT.Simplicial.UniverseExtension.Codes
