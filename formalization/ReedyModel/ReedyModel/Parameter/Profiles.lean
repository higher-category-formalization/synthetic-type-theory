import ReedyModel.Parameter.Objects

/-!
# Classifier comparisons for both dialects of the ordinary layer

The calculation uses the same de Bruijn expressions for Foundation and
the open-parameter pilot. At each variable binder the ambient object is
extended by the appropriate display. Neither a contractibility code nor
an equivalence code is supplied by the interpreter.
-/
namespace RSTT.Simplicial.Split.Parameter
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section

/-- The common fragment at a fixed number of point variables. -/
structure Language where
  Ty : Nat → Type
  Tm : Nat → Type
  wk : ∀ {m}, Ty m → Ty (m+1)
  up : ∀ {m}, Tm m → Tm (m+1)
  var : ∀ {m}, Tm (m+1)
  pi : ∀ {m}, Ty m → Ty (m+1) → Ty m
  sigma : ∀ {m}, Ty m → Ty (m+1) → Ty m
  path : ∀ {m}, Ty m → Tm m → Tm m → Ty m
  diagram : ∀ {m} {I : Cube sig}, Shape I → Ty m → Ty m
  applyRestriction : ∀ {m} {I : Cube sig}, Shape I → Tm (m+1)
  wk_diagram : ∀ {m} {I : Cube sig} (D : Shape I) (A : Ty m),
    wk (diagram D A) = diagram D (wk A)

namespace Language
variable (L : Language) {m : Nat} {I : Cube sig} (D F : Shape I)
def arr (A C : L.Ty m) := L.pi A (L.wk C)
def contraction (A : L.Ty m) :=
  L.sigma A (L.pi (L.wk A) (L.path (L.wk (L.wk A)) (L.up L.var) L.var))

def criterion (A : L.Ty m) :=
  let P := L.diagram F A
  let Q := L.diagram D A
  L.pi Q <| L.contraction <| L.sigma (L.wk P)
    (L.path (L.wk (L.wk Q)) (L.applyRestriction D) (L.up L.var))
end Language

/-- An environment over W describes a generalized element of an ordinary
context. The two relations may be partial. The operation of extending
the environment only requires a type with a specified interpretation. -/
structure Profile (L : Language) where
  Env : Nat → Double.{u} → Type (u+1)
  ty : ∀ {m W}, Env m W → L.Ty m → TypeOver W → Prop
  tm : ∀ {m W}, Env m W → L.Ty m → L.Tm m → (A : TypeOver W) → A.Value → Prop
  extend : ∀ {m W} {e : Env m W} {a : L.Ty m} {A : TypeOver W},
    ty e a A → Env (m+1) A.total

namespace Profile
variable {L : Language} {m : Nat} {W : Double.{u}} {I : Cube sig}
  (P : Profile.{u} L)

/-- Ordinary formation laws, weakening, and the behavior of empty
boundary diagrams and their generic restriction. -/
structure Laws : Prop where
  weaken : ∀ {m W} {e : P.Env m W} {a b A B} (d : P.ty e a A),
    P.ty e b B → P.ty (P.extend d) (L.wk b) (B.pull A.projection)
  newest : ∀ {m W} {e : P.Env m W} {a A} (d : P.ty e a A),
    P.tm (P.extend d) (L.wk a) L.var (A.pull A.projection) (fresh A)
  older : ∀ {m W} {e : P.Env m W} {a b A B t x} (d : P.ty e a A),
    P.tm e b t B x → P.tm (P.extend d) (L.wk b) (L.up t) (B.pull A.projection)
      (Sec.pull x A.projection)
  pi : ∀ {m W} {e : P.Env m W} {a b A B} (d : P.ty e a A),
    P.ty (P.extend d) b B → P.ty e (L.pi a b) (TypeOver.pi A B)
  sigma : ∀ {m W} {e : P.Env m W} {a b A B} (d : P.ty e a A),
    P.ty (P.extend d) b B → P.ty e (L.sigma a b) (TypeOver.sigma A B)
  path : ∀ {m W} {e : P.Env m W} {a A s t x y}, P.ty e a A →
    P.tm e a s A x → P.tm e a t A y → P.ty e (L.path a s t) (TypeOver.identity A x y)
  diagrams : ∀ {m W} {e : P.Env m W} {a A} {I : Cube sig} (F : Shape I),
    P.ty e a A → P.ty e (L.diagram F a) (diagrams A F)
  applyRestriction : ∀ {m W} {e : P.Env m W} {a A} {I : Cube sig} {D F : Shape I}
    (i : Shape.Inclusion theory D F) (_d : P.ty e a A)
    (f : P.ty e (L.diagram F a) (Parameter.diagrams A F)),
    P.tm (P.extend f) (L.wk (L.diagram D a)) (L.applyRestriction D)
      ((Parameter.diagrams A D).pull (Parameter.diagrams A F).projection)
      (restrict A i)

namespace Laws
variable {P} (H : P.Laws) {e : P.Env m W} {a b : L.Ty m} {A B : TypeOver W}
include H

theorem arrow (d : P.ty e a A) (t : P.ty e b B) :
    P.ty e (L.arr a b) (Parameter.arrow A B) :=
  H.pi d (H.weaken d t)

theorem contract (d : P.ty e a A) : P.ty e (L.contraction a) (Parameter.contract A) :=
  let v := H.weaken d d
  H.sigma d (H.pi v (H.path (H.weaken v v) (H.older v (H.newest d)) (H.newest v)))

/-- Both diagram names can be presented by reindexed names. Only
the map out of the generic extension variable needs to be checked. -/
theorem atNames {D F : Shape I} (i : Shape.Inclusion theory D F)
    (d : P.ty e a A)
    {b c : L.Ty m} (hb : b = L.diagram F a) (hc : c = L.diagram D a)
    {p : Hom W (Restriction.parameter F A.d.ok).V}
    {q : Hom W (Restriction.parameter D A.d.ok).V}
    (hp : p = Restriction.code F A.d.p A.name)
    (hq : q = Restriction.code D A.d.p A.name)
    (f : P.ty e b ⟨Restriction.parameter F A.d.ok,p⟩)
    (x : Sec (Restriction.maps D A.d.p) (q.comp (Sec.drop (Restriction.maps F A.d.p) p)))
    (hx : x.map = (Double.restrict (horizontal (inclusion i)) A.d.E).comp
      (Sec.var (Restriction.maps F A.d.p) p).map) :
    P.tm (P.extend f) (L.wk c) (L.applyRestriction D)
      ((Family.mk (Restriction.parameter D A.d.ok) q).pull
        (Sec.drop (Restriction.maps F A.d.p) p)) x := by
  subst b c p q
  have z : x = restrict A i := Sec.ext hx
  subst x
  exact H.applyRestriction i d f

theorem criterion {D F : Shape I} (i : Shape.Inclusion theory D F)
    (d : P.ty e a A) : P.ty e (L.criterion D F a) (test A i) := by
  let q := H.diagrams D d
  let p := H.weaken q (H.diagrams F d)
  let v := H.weaken q d
  refine H.pi q (H.contract (H.sigma p (H.path (H.weaken p (H.weaken q q))
    ?_ (H.older p (H.newest q)))))
  let g := (Parameter.diagrams A D).projection
  exact H.atNames i v (L.wk_diagram F a) (L.wk_diagram D a)
    (Restriction.code_pull F A.d.p A.name g).symm
    (Restriction.code_pull D A.d.p A.name g).symm p _ rfl
end Laws
end Profile
end
end RSTT.Simplicial.Split.Parameter
