import TriangulatedModel.ContextUniverse

/-! # Term transport and dependent operations on small universe names -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Γ Δ : Cubes.{u+1}}

namespace Family
variable (A : Family Γ) (h : A.d.Bounded)

def quoteTerm (a : A.Value) : (decode (A.classify h)).Value :=
  ⟨a.val ≫ A.d.tag h,by
    change (_ ≫ _) ≫ Universe.generic = A.name ≫ A.d.name h
    rw [Category.assoc,(A.d.names h).w,← Category.assoc,a.2]⟩

def unquoteTerm (a : (decode (A.classify h)).Value) : A.Value :=
  ⟨(A.d.names h).lift a.val A.name a.2,(A.d.names h).lift_snd _ _ _⟩

def quoteEquiv : A.Value ≃ (decode (A.classify h)).Value where
  toFun := A.quoteTerm h
  invFun := A.unquoteTerm h
  left_inv a := by
    apply Subtype.ext
    apply (A.d.names h).hom_ext
    · exact (A.d.names h).lift_fst _ _ _
    · exact (A.unquoteTerm h _).2.trans a.2.symm
  right_inv a := Subtype.ext ((A.d.names h).lift_fst _ _ _)

theorem quoteTerm_pull (a : A.Value) (f : Δ ⟶ Γ) :
    ((A.pull f).quoteTerm h (substitute a f)).val = f ≫ (A.quoteTerm h a).val :=
  Category.assoc _ _ _

end Family

namespace Code
variable (a : (universeType Γ).Value) (b : (universeType (decode a).total).Value)

def pi : (universeType Γ).Value :=
  ((decode a).pi (decode b)).classify (Display.decode_bounded.pi Display.decode_bounded)

def sigma : (universeType Γ).Value :=
  ((decode a).sigma (decode b)).classify (Display.decode_bounded.sigma Display.decode_bounded)

def identity (s t : (decode a).Value) : (universeType Γ).Value :=
  ((decode a).identity s t).classify Display.decode_bounded.identity

def piTerms : (decode (pi a b)).Value ≃ (decode b).Value :=
  (((decode a).pi (decode b)).quoteEquiv (Display.decode_bounded.pi Display.decode_bounded)).symm.trans
    ⟨(decode a).body (decode b),(decode a).lam (decode b),(decode a).eta (decode b),
      (decode a).beta (decode b)⟩

def sigmaTerms : (decode (sigma a b)).Value ≃ ((decode a).sigma (decode b)).Value :=
  (((decode a).sigma (decode b)).quoteEquiv
    (Display.decode_bounded.sigma Display.decode_bounded)).symm

def identityTerms (s t : (decode a).Value) :
    (decode (identity a s t)).Value ≃ ((decode a).identity s t).Value :=
  (((decode a).identity s t).quoteEquiv Display.decode_bounded.identity).symm

variable (f : Δ ⟶ Γ)

theorem pi_pull : pi (change a f) (change b ((decode a).lift f)) = change (pi a b) f := by
  apply Subtype.ext
  let A := decode a
  let C := decode b
  let k := (A.pi C).d.name (Display.decode_bounded.pi Display.decode_bounded)
  change (A.pull f).encode (C.pull (A.lift f)) ≫ k = f ≫ A.encode C ≫ k
  rw [Family.encode_pull,Category.assoc]

theorem sigma_pull :
    sigma (change a f) (change b ((decode a).lift f)) = change (sigma a b) f := by
  apply Subtype.ext
  let A := decode a
  let C := decode b
  let k := (A.sigma C).d.name (Display.decode_bounded.sigma Display.decode_bounded)
  change (A.pull f).encode (C.pull (A.lift f)) ≫ k = f ≫ A.encode C ≫ k
  rw [Family.encode_pull,Category.assoc]

theorem identity_pull (s t : (decode a).Value) :
    identity (change a f) (substitute s f) (substitute t f) = change (identity a s t) f := by
  apply Subtype.ext
  let A := decode a
  let k := (A.identity s t).d.name Display.decode_bounded.identity
  have e : ((A.pull f).identity (substitute s f) (substitute t f)).name =
      f ≫ (A.identity s t).name :=
    eq_of_heq (Family.mk.inj (A.identity_pull s t f)).2
  exact (congrArg (· ≫ k) e).trans (Category.assoc _ _ _)

end Code
end RSTT.Triangulated.Context
