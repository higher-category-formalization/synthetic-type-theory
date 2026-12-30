import RezkGeometry.Rezk

/-! The edge underlying idtoiso at reflexivity, evaluated over any test object. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

variable {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i : Fin m} {ρ : PSub sig 0 0} {τ : TSub sig 0 0 m}
  {x : Hom W X} {c : Tm sig 0 m}

theorem idtoiso_at (l : Legal (@(model h).table) Γ e)
    (s : HasType B Γ c (isSegal (.symbol 0 ρ τ)))
    (t : HasType B Γ (.var i) (.symbol 0 ρ τ)) (u : Vertex h e i x) :
    ∃ z : (edge h x x).Value, Eval (@(model h).table) e
      (.fst (.app (Internal.idtoiso (.symbol 0 ρ τ) c (.var i) (.var i) (Internal.identityIso s t).term)
        (.refl (.var i)))) ((edge h x x).elem z) ∧
      uncurry z.map = (Pasting.Finite.equiv W X ((Pasting.Finite.identity X).comp x)).e := by
  obtain ⟨z,p,q⟩ := Agrees.atName (((model h).result (sendsRefl s t)).2 l)
    WF.nil (homForm t t) (lineName h l t t u u)
  refine ⟨z,p,?_⟩
  rw [Pasting.Finite.identity_at]
  have r := Lines.readVar (M := model h) q.invertExt.2.2
  exact Lines.proj (k := (T h _).tag) (r.trans (congrArg (fun v => Tagged.Elem.pull v (fst W Line)) u))

end
end RSTT.Simplicial.Split.Classified
