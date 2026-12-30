import DirectedUniverse.Inclusion

/-!
# From two dependent external declarations to ordinary codes

An external parameter X over a context B is given by a display p. A second
declaration has a display q over the extended context E. Allow an arbitrary
name for q on that context, so a substitution into the second arity can
occur between the declarations. Both declarations require chosen small
presentations for this particular coding. No condition on the cardinality
of their ambient contexts is added.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u
set_option backward.isDefEq.respectTransparency false

namespace Parameters

variable {X W B E C D : Double.{u+1}} {p : Hom E B} {q : Hom C D}

def name (S : Presentation.{u} p) (h : IsReedyLeftFibration (map p)) :=
  tests.classify S ((test_iff p).mpr h)

/-- One choice of slots gives the same underlying name whether the family
is classified before or after using its left lifting property. -/
theorem forget_name (S : Presentation.{u} p) (h : IsReedyLeftFibration (map p)) :
    embed.comp (name S h).name = (Codes.classify S h.1).name := rfl

variable (F : Classification p Codes.d) (G : Classification q Codes.d)
  {a : Hom X B} (b : Hom (Sec.context p a) D)

abbrev first (a : Hom X B) := F.name.comp a
abbrev second := G.name.comp (b.comp (Codes.Change.unpack F a))

theorem second_pull (g : Hom W X) :
    second F G (a := a.comp g) (b.comp (lift p a g)) =
      (second F G b).comp (lift Codes.d (first F a) g) := rfl

abbrev pi := Codes.pi (a := first F a) (second F G b)
abbrev sigma := Codes.sigma (a := first F a) (second F G b)

theorem pi_pull (g : Hom W X) :
    pi F G (a := a.comp g) (b.comp (lift p a g)) = (pi F G b).comp g :=
  Codes.pi_pull (a := first F a) (second F G b) g

theorem sigma_pull (g : Hom W X) :
    sigma F G (a := a.comp g) (b.comp (lift p a g)) = (sigma F G b).comp g :=
  Codes.sigma_pull (a := first F a) (second F G b) g

def body (s : Sec q b) : Codes.Term (second F G b) :=
  (G.encode s).pull (Codes.Change.unpack F a)

def recover (t : Codes.Term (second F G b)) : Sec q b :=
  G.decode ⟨t.map.comp (Codes.Change.pack F a),
    (congrArg (fun f => Hom.comp f (Codes.Change.pack F a)) t.lies).trans
      (congrArg (G.name.comp b).comp (Codes.Change.unpack_pack F a))⟩

theorem recover_body (s : Sec q b) : recover F G b (body F G b s) = s := by
  apply Eq.trans _ (G.beta s)
  apply congrArg G.decode
  exact Sec.ext (congrArg (G.encode s).map.comp (Codes.Change.unpack_pack F a))

theorem body_recover (t : Codes.Term (second F G b)) : body F G b (recover F G b t) = t := by
  unfold body recover
  rw [G.eta]
  exact Sec.ext (congrArg t.map.comp (Codes.Change.pack_unpack F a))

abbrev AmbientPi := Sec (function p q) (encode b).map

def toCode (s : AmbientPi b (q := q)) : Codes.Term (pi F G b) :=
  Codes.lam (a := first F a) (body F G b (applyAt b s))

def fromCode (t : Codes.Term (pi F G b)) : AmbientPi b (q := q) :=
  lam (recover F G b (Codes.applyAt (a := first F a) (b := second F G b) t))

theorem from_to (s : AmbientPi b (q := q)) : fromCode F G b (toCode F G b s) = s := by
  unfold fromCode toCode
  rw [Codes.pi_beta,recover_body,piEta]

theorem to_from (t : Codes.Term (pi F G b)) : toCode F G b (fromCode F G b t) = t := by
  unfold fromCode toCode
  rw [piBeta,body_recover,Codes.pi_eta]

/-- The square commutes even when the two parameter objects of the
ambient and decoded products are not literally the same local universe. -/
theorem lam_pull (s : Sec q b) (g : Hom W X) :
    (toCode F G (a := a.comp g) (b.comp (lift p a g))
      (lam (s.pull (lift p a g)))).map = (toCode F G b (lam s)).map.comp g := by
  unfold toCode
  rw [piBeta,piBeta]
  exact Codes.lam_pull (a := first F a) (body F G b s) g

end Parameters
end RSTT.Simplicial.DirectedUniverse
