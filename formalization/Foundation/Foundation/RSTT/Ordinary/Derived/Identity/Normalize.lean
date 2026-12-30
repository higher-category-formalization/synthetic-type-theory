import Foundation.RSTT.Ordinary.Derived.Identity.Based

/-!
# Normalizing the contraction of a contractible type

A contraction centered at c supplies h(x) : c = x with no computation rule.
To start at an arbitrary a use h(a)⁻¹ · h(x). Its value at a is
propositionally reflexivity by induction on h(a).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

def Tm.back (A : Ty S n m) (a b p : Tm S n m) : Tm S n m :=
  .transport A (A.toPoint a) a b p (.refl a)

def Tm.difference (A : Ty S n m) (a b c p q : Tm S n m) : Tm S n m :=
  .transport A (A.fromPoint b) a c q (.back A a b p)

theorem Tm.difference_sub (A : Ty S n m) (a b c p q : Tm S n m) (σ : TSub S n m l) :
    (difference A a b c p q).sub σ = difference (A.sub σ)
      (a.sub σ) (b.sub σ) (c.sub σ) (p.sub σ) (q.sub σ) := by
  simp only [difference, back, transport_sub, Ty.fromPoint_sub, Ty.toPoint_sub, sub]

def Derivation.back (e : HasType B Γ p (.path A a b)) :
    HasType B Γ (.back A a b p) (.path A b a) := by
  let x := e.regular.out.openPath.2.1
  rw [← Ty.toPoint_inst]
  exact x.toPoint.transport e (by rw [Ty.toPoint_inst]; exact .introId x)

def Derivation.difference (e : HasType B Γ p (.path A a b)) (g : HasType B Γ q (.path A a c)) :
    HasType B Γ (.difference A a b c p q) (.path A b c) := by
  let y := e.regular.out.openPath.2.2
  rw [← Ty.fromPoint_inst]
  exact y.fromPoint.transport g (by rw [Ty.fromPoint_inst]; exact e.back)

def Derivation.differenceBeta (x : HasType B Γ a A) :
    TmEq B Γ (.difference A a a a (.refl a) (.refl a)) (.refl a) (.path A a a) := by
  let r := Derivation.introId x
  have u := x.toPoint.transportBeta (d := .refl a) x (by rw [Ty.toPoint_inst]; exact r)
  rw [Ty.toPoint_inst] at u
  have v := x.fromPoint.transportBeta (d := .back A a a (.refl a)) x
    (by rw [Ty.fromPoint_inst]; exact r.back)
  rw [Ty.fromPoint_inst] at v
  exact v.trans u

def Derivation.differenceSelf (e : HasType B Γ p (.path A a b)) :
    Path B Γ (.path A b b) (.difference A a b b p p) (.refl b) := by
  let x := e.regular.out.openPath.2.1
  let y := x.genericPath
  let r := (y.difference y).regular.out
  let h := Derivation.pathF r (y.difference y) (.introId r.openPath.2.1)
  have t := Witness.inductPath h (by
    simp only [Ty.sub, Tm.difference_sub, Tm.sub, Ty.drop_two, Tm.drop_two]
    exact x.differenceBeta.toPath) e
  simp only [Ty.sub, Tm.difference_sub, Tm.sub, Ty.drop_two, Tm.drop_two] at t
  exact t

def Tm.spoke (d a : Tm S n m) : Tm S n m := .app d.snd a
def Tm.connect (A : Ty S n m) (d a b : Tm S n m) : Tm S n m :=
  .difference A d.fst a b (d.spoke a) (d.spoke b)

theorem Tm.connect_sub (A : Ty S n m) (d a b : Tm S n m) (σ : TSub S n m l) :
    (connect A d a b).sub σ = connect (A.sub σ) (d.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [connect, difference_sub, spoke, sub]

def Derivation.spoke (u : HasType B Γ d A.isContr) (x : HasType B Γ a A) :
    HasType B Γ (d.spoke a) (.path A d.fst a) := by
  have v := Derivation.snd u
  rw [Ty.cone_inst] at v
  have w := Derivation.app v x
  rw [Ty.fromPoint_inst] at w
  exact w

def Derivation.connect (u : HasType B Γ d A.isContr) (x : HasType B Γ a A) (y : HasType B Γ b A) :
    HasType B Γ (.connect A d a b) (.path A a b) :=
  (u.spoke x).difference (u.spoke y)

def Derivation.connectSelf (u : HasType B Γ d A.isContr) (x : HasType B Γ a A) :
    Path B Γ (.path A a a) (.connect A d a a) (.refl a) :=
  (u.spoke x).differenceSelf

end RSTT.Ordinary
