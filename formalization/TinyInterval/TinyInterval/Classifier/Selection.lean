import TinyInterval.Classifier.Spaces

/-! Selections at arbitrary parameters and at representables. -/

universe u v w t

namespace TinyInterval

open Cell

namespace Classifier

variable {X : Space.{u}} {U : Space.{v}} {E : Space.{w}} {T : Space.{t}}

def source (X : Space.{u}) : Map (power X) X where
  app P := X.res (endpoint P false)
  natural {P Q} a x := by
    change X.res (endpoint P false) (X.res (lift a) x) = X.res a (X.res _ x)
    rw [X.res_comp, endpoint_natural, X.res_comp]

/-- A test on the lifted arrow can be trivial or encode a local universal
property. The unique lift at each generalized element chooses a map on an
arbitrary parameter object. -/
def Selected (p : Map E U) (good : Test (power E)) (A : Map X U) : Prop :=
  ∀ P (x : X.obj P.next) a, p.app P a = U.res (endpoint P false) (A.app P.next x) →
    Unique fun l => Lift p (A.app P.next x) a l ∧ good.holds P l

def Selection (p : Map E U) (good : Test (power E)) (A : Map X U)
    (b : Map T (power X)) (a : Map T E) (l : Map T (power E)) : Prop :=
  (powerMap p).comp l = (powerMap A).comp b ∧ (source E).comp l = a ∧ good.Section l

theorem restrictLift (p : Map E U) {P Q : Cell} (f : Hom P Q)
    {g : U.obj Q.next} {a : E.obj Q} {l : E.obj Q.next} (h : Lift p g a l) :
    Lift p (U.res (lift f) g) (E.res f a) (E.res (lift f) l) := by
  constructor
  · rw [p.natural, h.1]
  · rw [E.res_comp, endpoint_natural, ← E.res_comp, h.2]

/-- The same parameter object T parametrizes the base edge, the source
and the entire lift. Naturality follows from the uniqueness part of
Selected. This is stronger than pointwise existence at global vertices. -/
theorem Selected.selection {p : Map E U} {good : Test (power E)} {A : Map X U}
    (h : Selected p good A) (b : Map T (power X)) (a : Map T E)
    (origin : p.comp a = A.comp ((source X).comp b)) :
    Unique (Selection p good A b a) := by
  have h' (P : Cell) (x : T.obj P) :=
    h P (b.app P x) (a.app P x)
      ((congrArg (fun f => Map.app f P x) origin).trans (A.natural _ _))
  let sel := fun P x => Classical.choose (h' P x)
  have ok := fun P x => (Classical.choose_spec (h' P x)).1
  have nat {P Q} (f : Hom P Q) (x : T.obj Q) :
      sel P (T.res f x) = E.res (lift f) (sel Q x) := by
    symm
    apply (Classical.choose_spec (h' P (T.res f x))).2
    refine ⟨?_, good.restrict f (ok Q x).2⟩
    rw [a.natural, b.natural]
    change Lift p (A.app _ (X.res (lift f) _)) _ _
    rw [A.natural]
    exact restrictLift p f (ok Q x).1
  refine ⟨⟨sel, nat⟩, ⟨Map.ext fun P x => (ok P x).1.1,
    Map.ext fun P x => (ok P x).1.2, fun P x => (ok P x).2⟩, ?_⟩
  intro l hl
  apply Map.ext
  intro P x
  exact (Classical.choose_spec (h' P x)).2 _ ⟨⟨congrArg (fun f => Map.app f P x) hl.1,
    congrArg (fun f => Map.app f P x) hl.2.1⟩, hl.2.2 P x⟩

def anyEdge (E : Space.{w}) : Test (power E) where
  holds _ _ := True
  restrict {_ _} _ {_} := id

theorem Covariant.selected {p : Map E U} {A : Map X U} (h : Covariant p A) :
    Selected p (anyEdge E) A := by
  intro P x a e
  obtain ⟨l, hl, u⟩ := h P x a e
  exact ⟨l, ⟨hl, trivial⟩, fun b hb => u b hb.1⟩

/-- Representable test spaces suffice to recover the cellwise condition.
The inverse uses the actual identity cell, preserving the chosen source. -/
theorem selected_of_representables {p : Map E U} {good : Test (power E)} {A : Map X U}
    (h : ∀ P (b : Map (represent P) (power X)) (a : Map (represent P) E),
      p.comp a = A.comp ((source X).comp b) → Unique (Selection p good A b a)) :
    Selected p good A := by
  intro P x a origin
  let b := element (X := power X) (P := P) x
  have o : p.comp (element a) = A.comp ((source X).comp b) := by
    rw [← element_post, origin, ← A.natural]
    exact (element_post A _).trans (congrArg A.comp (element_post (source X) (P := P) x))
  obtain ⟨l, hl, u⟩ := h P b (element a) o
  refine ⟨l.app P (ident P), ⟨⟨?_, ?_⟩, hl.2.2 _ _⟩, ?_⟩
  · exact (congrArg (fun f : Map (represent P) (power U) => f.app P (ident P)) hl.1).trans
      (congrArg ((powerMap A).app P) ((power X).res_id x))
  · exact (congrArg (fun f : Map (represent P) E => f.app P (ident P)) hl.2.1).trans (E.res_id a)
  · intro k hk
    let m := element (X := power E) (P := P) k
    have hm : Selection p good A b (element a) m := by
      refine ⟨?_, ?_, fun _ f => good.restrict f hk.2⟩
      · exact (element_post (powerMap p) (P := P) k).symm.trans
          ((congrArg (fun t => element (X := power U) (P := P) t) hk.1.1).trans
          (element_post (powerMap A) (P := P) x))
      · exact (element_post (source E) (P := P) k).symm.trans
          (congrArg (fun t => element (X := E) (P := P) t) hk.1.2)
    exact ((power E).res_id k).symm.trans (congrArg (fun f : Map (represent P) (power E) => f.app P (ident P)) (u m hm))

end Classifier

end TinyInterval
