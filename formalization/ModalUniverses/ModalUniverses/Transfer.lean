import ModalUniverses.LiftSound

/-! Relative soundness for all proof trees. The conclusion uses the
existing raw evaluation, including when it is a dependent product. -/
namespace RSTT.ModalSTT.Directed
variable {th : ModalTheory} {g A : Raw}

theorem Proves.type (reg : Regular th) (p : Proves th g A) : Derives th (.t g A) := by
  induction p with
  | term t => exact t.typeOf reg
  | @unique g d a b l x y z _ _ => exact .path d.c b.type y.typed z.typed
  | convert _ h ih => exact .convT ih (.refl _) h
  | reindex h g q t _ _ => exact .pull h g q t
  | lam g a b _ _ => exact .pi g a b
  | funext g a b x y _ _ => exact .path g (.pi g a b) (.lam g a b x) (.lam g a b y)

end RSTT.ModalSTT.Directed

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

def Realizes (ρ : Nat → Value.{u+1}) (g a : Raw) : Prop :=
  ∃ (G : World.{u+1}) (A : Fam G), eval ρ g = .c G ∧ eval ρ a = .t G A ∧ Nonempty A.Value

namespace Reading
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}} {G : World.{u+1}}
    {D : Scope th g} (r : Reading ρ D G)
local notation "ev" => eval ρ

theorem section_of {A : Fam G} {a} (e : ev g = .c G) (t : ev a = .t G A)
    (h : Realizes ρ g a) : Nonempty A.Value := by
  obtain ⟨K,B,hk,hb,p⟩ := h
  cases Value.c.inj (hk.symm.trans e)
  cases eq_of_heq (Value.t.inj (hb.symm.trans t)).2
  exact p

include r in
theorem context_of {h} (c : Derives th (.c h)) : ∃ K, ev h = .c K := by
  have e := sound r.model c
  simp only [Fact.map] at e
  generalize ev h = v at e ⊢
  cases e
  exact ⟨_,rfl⟩

include r in
theorem transfer {h a} (p : Proves th h a) : Realizes ρ h a := by
  induction p with
  | @term h a x t =>
    have v := sound r.model t
    simp only [Fact.map] at v
    generalize ev x = z, eh : ev h = w, ea : ev a = u at v
    cases v
    exact ⟨_,_,eh,ea,⟨by assumption⟩⟩
  | @unique h d a b l x y z s t =>
    obtain ⟨K,e⟩ := r.context_of d.c
    let q : Reading ρ d K := ⟨r.model,r.codes,r.interval,r.ends,e⟩
    refine ⟨K,_,e,?_,q.unique s t⟩
    change run .path [ev h,ev b.el,ev y.val,ev z.val] = _
    rw [e,q.el_eval,q.point_eval,q.point_eval,run_path]
  | convert _ eq ih =>
    obtain ⟨K,A,e,t,v⟩ := ih
    exact ⟨K,A,e,(Holds.equal (sound r.model eq)).symm.trans t,v⟩
  | @reindex h j q a c _ s _ _ ih =>
    obtain ⟨K,e⟩ := r.context_of c
    obtain ⟨J,A,z,t,⟨x⟩⟩ := ih
    obtain ⟨f,hf⟩ := r.sub s e z
    refine ⟨K,A.pull f,e,?_,⟨x.pull f⟩⟩
    change run .pull [ev j,ev h,ev q,ev a] = _
    rw [e,z,hf,t,run_pull]
  | @lam h a b c u v _ ih =>
    obtain ⟨K,e⟩ := r.context_of c
    obtain ⟨A,s⟩ := r.family_eval u e
    have d : ev (.ext h a) = .c (K.extend A) := by
      change run .ext [ev h,ev a] = _
      rw [e,s,run_ext]
    obtain ⟨B,t⟩ := r.family_eval v d
    obtain ⟨x⟩ := section_of d t ih
    refine ⟨K,TypeOver.pi A B,e,?_,⟨Split.lam x⟩⟩
    change run .pi [ev h,ev a,ev b] = _
    rw [e,s,t,run_pi]
  | @funext h a b x y c u v hx hy _ ih =>
    obtain ⟨K,e⟩ := r.context_of c
    obtain ⟨A,s⟩ := r.family_eval u e
    have d : ev (.ext h a) = .c (K.extend A) := by
      change run .ext [ev h,ev a] = _
      rw [e,s,run_ext]
    obtain ⟨B,t⟩ := r.family_eval v d
    obtain ⟨X,xx⟩ := r.term hx d t
    obtain ⟨Y,yy⟩ := r.term hy d t
    have p : ev (.path (.ext h a) b x y) = .t (K.extend A) (TypeOver.identity B X Y) := by
      change run .path [ev (.ext h a),ev b,ev x,ev y] = _
      rw [d,t,xx,yy,run_path]
    obtain ⟨z⟩ := section_of d p ih
    refine ⟨K,_,e,?_,path_lam (A:=A) (B:=B) (x:=X) (y:=Y) z⟩
    change run .path [ev h,run .pi [ev h,ev a,ev b],
      run .lam [ev h,ev a,ev b,ev x],run .lam [ev h,ev a,ev b,ev y]] = _
    rw [e,s,t,xx,yy,run_pi,run_lam,run_lam,run_path]

theorem naturality {a b : Code D} (t : Operation th) (k : Directed.Map a b) (x : Pt a) :
    Nonempty (TypeOver.identity (r.decoded b) (r.point (t.apply (k.app x)))
      (r.point (k.app (t.apply x)))).Value := by
  refine section_of r.context ?_ (r.transfer (Directed.naturality t k x))
  change run .path [ev g,ev b.el,ev (t.apply (k.app x)).val,ev (k.app (t.apply x)).val] = _
  rw [r.context,r.el_eval,r.point_eval,r.point_eval,run_path]

end Reading
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
