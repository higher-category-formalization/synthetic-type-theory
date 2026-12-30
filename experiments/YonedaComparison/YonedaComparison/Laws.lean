import YonedaComparison.Programs

/-!
# The two program laws

Use the local identity rule for computation. For recovery, evaluate
at a variable arrow, use the contraction of the based arrow object
to transport along that arrow and use section extensionality.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {n m l : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {x y c f u g : Tm sig n m}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}


/-- The endpoint computation agrees with the independent evaluator of
ordinary abstraction and extension application in SimplicialModels. -/
theorem Local.endpointTerm {b t : Hom W D} {G : Families.Profile m}
    (e : Env E W B G) (w : WF B.cube B.faces) (S : Strict p)
    (d : Directed b t) (a : Sec p b) :
    (Certificate.code G w 1).applyTo e (S.lift d a).term.map =
      (run S d.term a (body c f u)).down.map :=
  (S.eval e w d a).trans (congrArg Sec.map (ofArrow S d a).symm)

/-- Section extensionality needs all generalized arrows. In fact the
single generic based arrow suffices. -/
theorem section_ext {h k : Sec p (Based.π j)}
    (e : ∀ {t : Hom (Based.Object j) D}
        (d : Directed.Arrows (j.comp (Families.unique _)) t),
        applySection h d = applySection k d) :
    h = k := by
  let v : Sec (Based.π j) (Based.π j) := ⟨.id _, rfl⟩
  have eq := congrArg Sec.map (e (Based.asTerm v))
  change h.map.comp (Based.ofTerm (Based.asTerm v)).map =
    k.map.comp (Based.ofTerm (Based.asTerm v)).map at eq
  rw [Based.section_roundtrip] at eq
  exact Sec.ext eq

namespace Program

variable (n : Nat) (S : Strict p)

theorem identityAt (a : Sec p j) :
    applySection (t := j) (Families.Covariant.Yoneda.extend S a) (Directed.refl j).term = a := by
  have h := Families.Covariant.Yoneda.atTerm (a := j) S a (x := j) (Directed.refl j).term
  exact (Sec.ext h).trans ((congrArg (fun d : Directed j j => S.transport d a)
    (Directed.ofTerm_term (Directed.refl j))).trans (S.identity a))

/-- Restrict the contraction to the supplied arrow. Its image under
the section is a dependent arrow. In a strict display this already
determines the transported element. -/
theorem componentPath (h : Sec p (Based.π j)) {t : Hom W D}
    (d : Directed.Arrows (j.comp (Families.unique W)) t) :
    S.transport (Directed.ofTerm d)
      (((atId n).run p j (args j S .maps h)).down.pull (Families.unique W)) =
      applySection h d := by
  rw [← evalBeta, ev_run]
  let k := (Based.ofTerm d).map
  let l := (Based.contraction j).pre k
  apply S.target
  refine ⟨l.post h.map, ?_⟩
  have eq : (Based.π j).comp l.run = (Directed.ofTerm d).run :=
    (congrArg (fun q => Hom.comp q (over k intervalObject)) (Based.projection j)).trans
      (congrArg Directed.run (Based.read_classify (Directed.ofTerm d)))
  exact (congrArg (fun q => Hom.comp q l.run) h.lies).trans eq

end Program
end RSTT.Simplicial.Transfer.YonedaComparison
