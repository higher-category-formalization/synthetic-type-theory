import TriangulatedModel.Plain
import LICSModes.Morphisms

/-!
# Elaboration graph for the LICS modal fragment

Each node carries the raw syntax, the semantic context and its actual
value. Pairing requires an elaborated term in the locked context.
Composition and term substitution compute on both sides. Consequently
the image of a key can depend on the locks even though its underlying
tuple consists entirely of variables.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] kanQuillenModelCategory

open ModeAction
namespace Scope

section
variable {l m n : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}
  {X Y Z : Cubes.{u}} {G : Scope Γ X} {D : Scope Δ Y} {T : Scope Θ Z}

def unitType (X : Cubes.{u}) : Family X :=
  ⟨⟨_,_,𝟙 (⊤_ Cubes),by infer_instance⟩,terminal.from X⟩

def unitTerm (X : Cubes.{u}) : (unitType X).Value :=
  ⟨terminal.from X,Category.comp_id _⟩

abbrev entry (G : Scope Γ X) (i : Fin n) (h : Γ.use i .plain) : Element X :=
  G.lookup i .plain h

abbrev readEntry (G : Scope Γ X) (i : Fin n) (h : Γ.use i .plain) :
    (G.entry i h).type.Value := ⟨(G.entry i h).point,rfl⟩

end

inductive Statement where
  | ctx {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X)
  | ty {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) (a : Expr n) (A : Family X)
  | tm {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) (x a : Expr n)
      (A : Family X) (t : A.Value)
  | sub {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {X Y : Cubes.{u}} (G : Scope Γ X)
      (D : Scope Δ Y) (s : Subst m n) (f : X ⟶ Y)

def Statement.judgment (j : Statement.{u}) : Prop := match j with
  | .ctx (Γ := Γ) _ => Valid Γ
  | .ty (Γ := Γ) _ a _ => Derives Γ (.ty a)
  | .tm (Γ := Γ) _ x a _ _ => Derives Γ (.tm x a)
  | .sub (Γ := Γ) (Δ := Δ) _ _ s _ => Morph Γ Δ s

inductive Elab : Statement.{u} → Prop where
  | empty : Elab (.ctx (empty.{u}))
  | extend {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode}
      {a : Expr n} {A : Family ((lock μ).obj X)} :
      Elab (.ctx G) → Elab (.ty (G.locked μ) a A) → Elab (.ctx (G.snoc μ a A))
  | close {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} (μ : Mode) : Elab (.ctx G) → Elab (.ctx (G.locked μ))
  | var {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} (i : Fin n) (h : Γ.use i .plain) :
      Elab (.tm G (.var i) (Γ.type i) (G.entry i h).type (G.readEntry i h))
  | one {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} : Elab (.ty G .one (unitType X))
  | star {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} : Elab (.tm G .star .one (unitType X) (unitTerm X))
  | sigma {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a : Expr n} {A : Family X} {c : Expr (n+1)} {C : Family A.total} :
      Elab (.ty G a A) → Elab (.ty (G.snoc .plain a A) c C) → Elab (.ty G (.sigma a c) (A.sigma C))
  | pack {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a x y : Expr n} {A : Family X} {c : Expr (n+1)} {C : Family A.total}
      {t : A.Value} {b : (C.pull (A.graph t)).Value} :
      Elab (.ty G a A) → Elab (.ty (G.snoc .plain a A) c C) →
      Elab (.tm G x a A t) → Elab (.tm G y (c.sub (LICS.single x)) (C.pull (A.graph t)) b) →
      Elab (.tm G (.pair x y) (.sigma a c) (A.sigma C) (A.pack C t b))
  | fst {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a z : Expr n} {A : Family X} {c : Expr (n+1)} {C : Family A.total}
      {t : (A.sigma C).Value} : Elab (.tm G z (.sigma a c) (A.sigma C) t) →
      Elab (.tm G (.fst z) a A (A.first C t))
  | snd {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a z : Expr n} {A : Family X} {c : Expr (n+1)} {C : Family A.total}
      {t : (A.sigma C).Value} : Elab (.tm G z (.sigma a c) (A.sigma C) t) →
      Elab (.tm G (.snd z) (c.sub (LICS.single (.fst z)))
        (C.pull (A.graph (A.first C t))) (A.second C t))
  | path {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a x y : Expr n} {A : Family X} {t v : A.Value} :
      Elab (.ty G a A) → Elab (.tm G x a A t) → Elab (.tm G y a A v) →
      Elab (.ty G (.path a x y) (A.identity t v))
  | refl {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a x : Expr n} {A : Family X} {t : A.Value} :
      Elab (.ty G a A) → Elab (.tm G x a A t) →
      Elab (.tm G (.refl x) (.path a x x) (A.identity t t) (A.refl t))
  | ind {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a x y z d : Expr n} {m : Expr (n+2)} {A : Family X} {t v : A.Value}
      {p : (A.identity t v).Value} {M : Family (A.dependent t).total}
      {b : (M.pull (A.atRefl t)).Value} :
      Elab (.ty G a A) → Elab (.tm G x a A t) → Elab (.ty (G.paths a x A t) m M) →
      Elab (.tm G d (m.sub (LICS.double x (.refl x))) (M.pull (A.atRefl t)) b) →
      Elab (.tm G y a A v) → Elab (.tm G z (.path a x y) (A.identity t v) p) →
      Elab (.tm G (.ind m d y z) (m.sub (LICS.double y z)) (M.pull (A.double t v p))
        (A.ind t M b v p))
  | conv {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {a b x : Expr n} {A : Family X} {t : A.Value} :
      Elab (.tm G x a A t) → Elab (.ty G b A) → Derives Γ (.teq a b) → Elab (.tm G x b A t)
  | pi {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode}
      {a : Expr n} {A : Family ((lock μ).obj X)} {c : Expr (n+1)} {C : Family (Locked.total μ A)} :
      Elab (.ty (G.locked μ) a A) → Elab (.ty (G.snoc μ a A) c C) →
      Elab (.ty G (.pi μ a c) (Locked.pi μ A C))
  | lam {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode}
      {a : Expr n} {A : Family ((lock μ).obj X)} {c x : Expr (n+1)}
      {C : Family (Locked.total μ A)} {t : C.Value} :
      Elab (.ty (G.locked μ) a A) → Elab (.ty (G.snoc μ a A) c C) →
      Elab (.tm (G.snoc μ a A) x c C t) →
      Elab (.tm G (.lam μ a x) (.pi μ a c) (Locked.pi μ A C) (Locked.lam μ A C t))
  | ap {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode} {A : Family ((lock μ).obj X)}
      {C : Family (Locked.total μ A)}
      {a x z : Expr n} {c : Expr (n+1)} {t : A.Value} {f : (Locked.pi μ A C).Value} :
      Elab (.tm G z (.pi μ a c) (Locked.pi μ A C) f) →
      Elab (.tm (G.locked μ) x a A t) →
      Elab (.tm G (.ap μ z x) (c.sub (LICS.single x)) (C.pull (Locked.graph μ A t))
        (Locked.app μ A C f t))
  | box {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode}
      {A : Family ((lock μ).obj X)} (R : Locked.Factor μ A)
      {a : Expr n} :
      Elab (.ty (G.locked μ) a A) → Elab (.ty G (.box μ a) (Locked.boxAt μ A R))
  | intro {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {μ : Mode}
      {A : Family ((lock μ).obj X)} (R : Locked.Factor μ A)
      {a x : Expr n} {t : A.Value} :
      Elab (.tm (G.locked μ) x a A t) →
      Elab (.tm G (.intro μ x) (.box μ a) (Locked.boxAt μ A R) (Locked.introAt μ A R t))
  | letMod {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X} {ν μ : Mode}
      {A : Family ((lock μ).obj ((lock ν).obj X))}
      {R : Locked.Factor μ A} {M : Family (Locked.target ν μ A R)}
      {a x : Expr n} {c y : Expr (n+1)} {b : (M.pull (Locked.branch ν μ A R)).Value}
      {t : (Locked.boxAt μ A R).Value} :
      Elab (.ty ((G.locked ν).locked μ) a A) →
      Elab (.ty (G.snoc ν (.box μ a) (Locked.boxAt μ A R)) c M) →
      Elab (.tm (G.snoc (ν ⋆ μ) a (Locked.combined ν μ A)) y (c.sub (LICS.branch μ))
        (M.pull (Locked.branch ν μ A R)) b) →
      Elab (.tm (G.locked ν) x (.box μ a) (Locked.boxAt μ A R) t) →
      Elab (.tm G (.letMod ν μ c x y) (c.sub (LICS.single x)) (M.pull (Locked.graph ν _ t))
        (Locked.letMod ν μ A R M b t))
  | ident {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) : Elab (.sub G G Expr.var (𝟙 X))
  | comp {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {m : Nat} {Δ : Ctx m} {Y : Cubes.{u}} {D : Scope Δ Y}
      {l : Nat} {Θ : Ctx l} {Z : Cubes.{u}} {T : Scope Θ Z}
      {s : Subst m n} {f : X ⟶ Y} {r : Subst l m} {g : Y ⟶ Z} :
      Elab (.sub G D s f) → Elab (.sub D T r g) →
      Elab (.sub G T (fun i => (r i).sub s) (f ≫ g))
  | under {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {m : Nat} {Δ : Ctx m} {Y : Cubes.{u}} {D : Scope Δ Y} (μ : Mode)
      {s : Subst m n} {f : X ⟶ Y} :
      Elab (.sub G D s f) → Elab (.sub (G.locked μ) (D.locked μ) s ((lock μ).map f))
  | combine {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) (ν μ : Mode) :
      Elab (.sub (G.locked (ν ⋆ μ)) ((G.locked ν).locked μ) Expr.var ((compLock ν μ).inv.app X))
  | separate {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) (ν μ : Mode) :
      Elab (.sub ((G.locked ν).locked μ) (G.locked (ν ⋆ μ)) Expr.var ((compLock ν μ).hom.app X))
  | keyMap {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) {μ ν : Mode} (h : Cell μ ν) :
      Elab (.sub (G.locked ν) (G.locked μ) (LICS.keyMap Γ h) ((key h).app X))
  | proj {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} (G : Scope Γ X) (μ : Mode) (a : Expr n) (A : Family ((lock μ).obj X)) :
      Elab (.sub (G.snoc μ a A) G wk (Locked.projection μ A))
  | pair {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {m : Nat} {Δ : Ctx m} {Y : Cubes.{u}} {D : Scope Δ Y} {μ : Mode} {a : Expr m}
      {A : Family ((lock μ).obj Y)}
      {s : Subst m n} {f : X ⟶ Y} {x : Expr n} {t : (Locked.subst μ A f).Value} :
      Elab (.sub G D s f) → Elab (.tm (G.locked μ) x (a.sub s) (Locked.subst μ A f) t) →
      Elab (.sub G (D.snoc μ a A) (Fin.cases x s) (Locked.pair μ A f t))
  | subTy {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {m : Nat} {Δ : Ctx m} {Y : Cubes.{u}} {D : Scope Δ Y}
      {s : Subst m n} {f : X ⟶ Y} {a : Expr m} {A : Family Y} :
      Elab (.sub G D s f) → Elab (.ty D a A) → Elab (.ty G (a.sub s) (A.pull f))
  | subTm {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
      {m : Nat} {Δ : Ctx m} {Y : Cubes.{u}} {D : Scope Δ Y}
      {s : Subst m n} {f : X ⟶ Y} {a x : Expr m} {A : Family Y} {t : A.Value} :
      Elab (.sub G D s f) → Elab (.tm D x a A t) →
      Elab (.tm G (x.sub s) (a.sub s) (A.pull f) (substitute t f))

theorem Elab.forget {j : Statement.{u}} (d : Elab j) : j.judgment := by
  induction d <;> simp only [Statement.judgment] at *
  case empty => exact .empty
  case extend a b => exact a.snoc b
  case close h => exact h.lock _
  case var h => exact .var h
  case one => exact .one
  case star => exact .star
  case sigma a c => exact .sigma a c
  case pack a c t b => exact .pair a c t b
  case fst t => exact .fst t
  case snd t => exact .snd t
  case path a t v => exact .path a t v
  case refl a t => exact .refl a t
  case ind a t m b v p => exact .ind a t m b v p
  case conv d t _ => exact .conv t d
  case pi a c => exact .pi a c
  case lam a c t => exact .lam a c t
  case ap f t => exact .ap f t
  case box h => exact .box h
  case intro h => exact .intro h
  case letMod a c b t =>
    rw [Ctx.lock_lock] at a
    exact .letMod a c b t
  case ident => exact .ident _
  case comp p q => exact .comp p q
  case under p => exact .lock p _
  case combine | separate => rw [Ctx.lock_lock]; exact .ident _
  case keyMap h => exact .key _ h
  case proj => exact .proj _ _ _
  case pair p t => exact .pair p t
  case subTy s h => exact h.sub s.ok
  case subTm s h => exact h.sub s.ok

end Scope
end RSTT.Triangulated.Context
