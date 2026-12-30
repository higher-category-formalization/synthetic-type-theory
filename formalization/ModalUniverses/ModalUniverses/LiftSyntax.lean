import ModalUniverses.Principles

/-! A directed proof judgment over ordinary raw types. Between two
ordinary endpoints a lift records a dependent term on the horizontal
interval. Uniqueness compares endpoints by ordinary paths. -/
namespace RSTT.ModalSTT.Directed
open Universe Derives

variable {th : ModalTheory} {g : Raw} {D : Scope th g}

structure Operation (th : ModalTheory) where
  val : Raw
  typed : Derives th (.m ctx fiber val)

def Operation.poly {f} (d : Scope th g) (hf : Derives th (.m .empty family f)) :
    Operation th :=
  let h := pull (ext d.b d.p) d.b (drop d.b d.p) d.p
  ⟨body f,.app d.b d.p h (.app .empty d.s (.pi d.b d.p h) hf)⟩

variable {a b : Code D}

def Operation.apply (t : Operation th) (x : Pt a) : Pt a where
  val := .term g ctx (.pair g base a.sub Points x.val) fiber t.val
  typed := by
    have c := ext D.b D.p
    have v := drop D.b D.p
    have h := pair D.c D.b a.typed D.p x.typed
    have e := pullComp D.c c h D.b v D.p
    have p := dropPair D.c D.b a.typed D.p x.typed
    exact convM (term D.c c h (pull c D.b v D.p) t.typed) (.refl _)
      (e.trans (congr .pull [g,base] [Points] p)) (.refl _)

def restrict (g l u : Raw) (i : Fin 2) :=
  Raw.term g (cyl g) (face g i) (.pull (cyl g) base l Points) u

/-- In the map rule the operation is used at every time, including
both faces. There is no premise or conclusion about commuting with k. -/
inductive Lift : Line a b → Pt a → Pt b → Prop where
| bind {l u t e₀ e₁ x y}
    (h : Derives th (.m (cyl g) (.pull (cyl g) base l Points) u))
    (start : Derives th (.eq (restrict g l u 0) x.val))
    (finish : Derives th (.eq (restrict g l u 1) y.val)) :
    Lift (.bind l t e₀ e₁) x y
| realize (k : Map a b) (x : Pt a) : Lift (.glue k) x (k.app x)
| map (t : Operation th) {l x y} : Lift l x y → Lift l (t.apply x) (t.apply y)

/-- Proof trees with a raw conclusion. Ordinary terms can be used
directly. The extra rules are proof rules, so a conclusion can be
abstracted and substituted without choosing a fresh raw proof atom. -/
inductive Proves (th : ModalTheory) : Raw → Raw → Prop where
| term {g A t : Raw} : Derives th (.m g A t) → Proves th g A
| unique {g : Raw} {d : Scope th g} {a b : Code d} {l : Line a b} {x y z} :
    Lift l x y → Lift l x z → Proves th g (.path g b.el y.val z.val)
| convert {g A B : Raw} : Proves th g A → Derives th (.eq A B) → Proves th g B
| reindex {g h q A : Raw} : Derives th (.c h) → Derives th (.c g) → Derives th (.s h g q) →
    Derives th (.t g A) → Proves th g A → Proves th h (.pull h g q A)
| lam {g A B : Raw} : Derives th (.c g) → Derives th (.t g A) → Derives th (.t (.ext g A) B) →
    Proves th (.ext g A) B → Proves th g (.pi g A B)
| funext {g A B x y : Raw} : Derives th (.c g) → Derives th (.t g A) →
    Derives th (.t (.ext g A) B) → Derives th (.m (.ext g A) B x) →
    Derives th (.m (.ext g A) B y) → Proves th (.ext g A) (.path (.ext g A) B x y) →
    Proves th g (.path g (.pi g A B) (.lam g A B x) (.lam g A B y))

def square (t : Operation th) (k : Map a b) (x : Pt a) :=
  Raw.path g b.el (t.apply (k.app x)).val (k.app (t.apply x)).val

theorem square_typed (t : Operation th) (k : Map a b) (x : Pt a) :
    Derives th (.t g (square t k x)) :=
  .path D.c b.type (t.apply (k.app x)).typed (k.app (t.apply x)).typed

/-- The internal naturality derivation. Both lifts lie over glue k.
The second starts at t_A(x), the initial face of the first. -/
theorem naturality (t : Operation th) (k : Map a b) (x : Pt a) : Proves th g (square t k x) :=
  .unique (.map t (.realize k x)) (.realize k (t.apply x))

theorem naturality_after {h q} (dh : Derives th (.c h)) (s : Derives th (.s h g q))
    (t : Operation th) (k : Map a b) (x : Pt a) :
    Proves th h (.pull h g q (square t k x)) :=
  .reindex dh D.c s (square_typed t k x) (naturality t k x)

end RSTT.ModalSTT.Directed
