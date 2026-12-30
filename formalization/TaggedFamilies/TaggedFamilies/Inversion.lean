import TaggedFamilies.Operations

/-!
# Recovering the arguments of a tagged family

Equality of tags first fixes the displays of the components. Equality of
the names then determines the parameters of these displays. No injectivity
or disjointness of operations on untagged displays is assumed.
-/
namespace RSTT.Simplicial.Split.Tagged.Ty
open Transfer Transfer.Double Families
universe u
noncomputable section
variable {X : Double.{u}}

private theorem binders {A B : Ty X} {P : Ty A.total} {Q : Ty B.total}
    (e : A.tag = B.tag) (f : P.tag = Q.tag)
    (v : HEq (encode P.name).map (encode Q.name).map) : A = B ∧ HEq P Q := by
  rcases A with ⟨a,x⟩
  rcases B with ⟨b,y⟩
  rcases P with ⟨c,p⟩
  rcases Q with ⟨d,q⟩
  change a = b at e
  change c = d at f
  subst b d
  have h : (encode p).map = (encode q).map := eq_of_heq v
  have r : x = y := (encode p).lies.symm.trans
    ((congrArg (proj a.display.p c.display.V).comp h).trans (encode q).lies)
  subst y
  have s : encode p = encode q := Sec.ext h
  have t : p = q := (decode_encode p).symm.trans ((congrArg decode s).trans (decode_encode q))
  subst q
  exact ⟨rfl,HEq.rfl⟩

theorem pi_inj {A B : Ty X} {P : Ty A.total} {Q : Ty B.total}
    (h : A.pi P = B.pi Q) : A = B ∧ HEq P Q := by
  obtain ⟨e,v⟩ := Ty.mk.inj h
  obtain ⟨a,b⟩ := Tag.pi.inj e
  exact binders a b v

theorem sigma_inj {A B : Ty X} {P : Ty A.total} {Q : Ty B.total}
    (h : A.sigma P = B.sigma Q) : A = B ∧ HEq P Q := by
  obtain ⟨e,v⟩ := Ty.mk.inj h
  obtain ⟨a,b⟩ := Tag.sigma.inj e
  exact binders a b v

theorem identity_inj {A B : Ty X} {x y : A.Value} {s t : B.Value}
    (h : A.identity x y = B.identity s t) : A = B ∧ HEq x s ∧ HEq y t := by
  rcases A with ⟨a,u⟩
  rcases B with ⟨b,v⟩
  have k : a = b := Tag.identity.inj (Ty.mk.inj h).1
  subst b
  have e : endpoints x y = endpoints s t := eq_of_heq (Ty.mk.inj h).2
  have i : x.map = s.map := congrArg (Sec.drop a.display.p a.display.p).comp e
  have j : y.map = t.map := congrArg (Sec.var a.display.p a.display.p).map.comp e
  have w : u = v := x.lies.symm.trans ((congrArg a.display.p.comp i).trans s.lies)
  subst v
  exact ⟨rfl,heq_of_eq (Sec.ext i),heq_of_eq (Sec.ext j)⟩

theorem extension_inj {I : Cube sig} {φ ψ : Shape I} {i j : Shape.Inclusion theory φ ψ}
    {P Q : Ty (prod X (horiz (shape ψ)))}
    {b : (P.pull (base X (horizontal (inclusion i)))).Value}
    {c : (Q.pull (base X (horizontal (inclusion j)))).Value}
    (h : extension i P b = extension j Q c) : P = Q ∧ HEq b c := by
  rcases P with ⟨a,u⟩
  rcases Q with ⟨d,v⟩
  have k : a = d := by
    have e : Tag.ext φ ψ a ⟨i⟩ = Tag.ext φ ψ d ⟨j⟩ := (Ty.mk.inj h).1
    cases e
    rfl
  subst d
  let r := horizontal (inclusion i)
  have e : Extension.name (i := r) (a := u) b = Extension.name (i := r) (a := v) c :=
    eq_of_heq (Ty.mk.inj h).2
  let z := postAt (horiz (shape φ)) a.display.p
  let t := restrict r a.display.V
  have x : curry u = curry v := congrArg (Sec.drop z t).comp e
  have y : curry b.map = curry c.map := congrArg (Sec.var z t).map.comp e
  have p : u = v := (uncurry_curry _).symm.trans ((congrArg uncurry x).trans (uncurry_curry _))
  subst v
  exact ⟨rfl,heq_of_eq (Sec.ext
    ((uncurry_curry _).symm.trans ((congrArg uncurry y).trans (uncurry_curry _))))⟩

theorem leaf_inj {i j : Nat} {D E : Display admissible.{u}} {x : Hom X D.V} {y : Hom X E.V}
    (h : leaf i D x = leaf j E y) : i = j ∧ D = E ∧ HEq x y :=
  let p := Ty.mk.inj h
  let k := Tag.leaf.inj p.1
  ⟨k.1,k.2,p.2⟩

end
end RSTT.Simplicial.Split.Tagged.Ty
