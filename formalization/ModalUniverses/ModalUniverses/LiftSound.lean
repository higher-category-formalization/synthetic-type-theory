import ModalUniverses.LiftSyntax

/-! Relative soundness of dependent lines, including ordinary
interval abstraction and pointwise application along a line. -/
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
namespace Reading
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}} {G : World.{u+1}}
    {D : Scope th g} (r : Reading ρ D G)
local notation "ev" => eval ρ

include r in
theorem pair_eval : ev Universe.ctx = .c pairCtx := by
  change run .ext [ev Universe.base,ev Universe.Points] = _
  rw [r.base_eval,r.codes.pts,run_ext]

include r in
theorem fiber_eval : ev Universe.fiber = .t pairCtx atPoint := by
  change run .pull [ev Universe.ctx,ev Universe.base,
    run .drop [ev Universe.base,ev Universe.Points],ev Universe.Points] = _
  rw [r.pair_eval,r.base_eval,r.codes.pts,run_drop,run_pull]

def operation (t : Operation th) : Val atPoint.{u} :=
  (r.term t.typed r.pair_eval r.fiber_eval).choose

theorem operation_eval (t : Operation th) : ev t.val = .m pairCtx atPoint (r.operation t) :=
  (r.term t.typed r.pair_eval r.fiber_eval).choose_spec

variable {a b : Code D}

theorem action (t : Operation th) (x : Pt a) :
    (r.point (t.apply x)).map = (self (r.operation t)).comp (r.point x).map := by
  let h := Sec.extend (r.address a) (r.point x)
  have e : genericPoint.comp (r.point x).map = h := by
    apply Hom.ext
    intro m n z
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (Hom.at (r.point x).lies z))) rfl)
  have q := r.point_eval (t.apply x)
  change run .term [ev g,ev Universe.ctx,run .pair [ev g,ev Universe.base,
    ev a.sub,ev Universe.Points,ev x.val],ev Universe.fiber,ev t.val] = _ at q
  rw [r.context,r.pair_eval,r.base_eval,r.address_eval,r.codes.pts,r.point_eval,r.fiber_eval,
    r.operation_eval] at q
  erw [run_pair G base (r.address a) points (r.point x),
    run_term G pairCtx h atPoint (r.operation t)] at q
  have u : r.point (t.apply x) = (r.operation t).pull h :=
    eq_of_heq (Value.m.inj q.symm).2.2
  rw [u]
  exact congrArg (r.operation t).map.comp e.symm

private theorem maps_eq {K : World.{u+1}} {c d : Hom K.obj Spaces.{u}}
    (x : Val (space K c)) (y : Val (space K d))
    (h : Value.m K _ x = .m K _ y) : x.map = y.map := by
  have u := eq_of_heq (Value.m.inj h).2.1
  unfold space at u
  have e : c = d := eq_of_heq (Family.mk.inj u).2
  subst d
  exact congrArg (fun w : Val (space K c) => w.map) (eq_of_heq (Value.m.inj h).2.2)

theorem lift {l : Line a b} {x : Pt a} {y : Pt b} (h : Directed.Lift l x y) :
    ∃ w : Hom G.obj (Transport.Lines Marked.{u}),
      (postAt intervalObject pointed).comp w = r.trace l ∧
      (atEnd _ 0).comp w = (r.point x).map ∧ (atEnd _ 1).comp w = (r.point y).map := by
  induction h with
  | realize k x =>
    obtain ⟨w,p,h,e⟩ := Pointed.realizing (r.asMap k) (r.asMap_over k) _ (r.point x).lies
    exact ⟨w,p,h,e.trans (r.output k x)⟩
  | map t _ ih =>
    obtain ⟨w,p,h,e⟩ := ih
    let f := self (r.operation t)
    refine ⟨(postAt intervalObject f).comp w,?_,?_,?_⟩
    · exact (congrArg (fun z => (postAt intervalObject z).comp w)
        (self_over (r.operation t))).trans p
    · exact (congrArg f.comp h).trans (r.action t _).symm
    · exact (congrArg f.comp e).trans (r.action t _).symm
  | @bind l u t e₀ e₁ x y h s f =>
    let z := (r.sub t r.cyl_eval r.base_eval).choose
    have hz : ev l = .s (cylinder G) base z := (r.sub t r.cyl_eval r.base_eval).choose_spec
    have ha : ev (.pull (cyl g) Universe.base l Universe.Points) =
        .t (cylinder G) (points.pull z) := by
      change run .pull [ev (cyl g),ev Universe.base,ev l,ev Universe.Points] = _
      rw [r.cyl_eval,r.base_eval,hz,r.codes.pts,run_pull]
    obtain ⟨v,hv⟩ := r.term h r.cyl_eval ha
    have endAt (i : Fin 2) {c : Code D} (p : Pt c)
        (d : Derives th (.eq (Directed.restrict g l u i) p.val)) :
        (atEnd _ i).comp (curry (v.map.comp (insertI G))) = (r.point p).map := by
      have e := Holds.equal (sound r.model d)
      change run .term [ev g,ev (cyl g),ev (Directed.face g i),
        ev (.pull (cyl g) Universe.base l Universe.Points),ev u] = ev p.val at e
      rw [r.context,r.cyl_eval,r.face_eval,ha,hv,r.point_eval,run_term] at e
      exact (at_curry _ _).trans (maps_eq (K:=G)
        (c:=points.name.comp (z.comp ((insertI G).comp (pinAt G.obj i))))
        (v.pull ((insertI G).comp (pinAt G.obj i))) (r.point p) e)
    exact ⟨curry (v.map.comp (insertI G)),congrArg curry
      (congrArg (fun k => Hom.comp k (insertI G)) v.lies),endAt 0 x s,endAt 1 y f⟩

theorem unique {l : Line a b} {x y z} (h : Directed.Lift l x y) (k : Directed.Lift l x z) :
    Nonempty (TypeOver.identity (r.decoded b) (r.point y) (r.point z)).Value := by
  obtain ⟨v,hv,s,f⟩ := r.lift h
  obtain ⟨w,hw,t,e⟩ := r.lift k
  have c := Pointed.compare hv hw (s.trans t.symm)
  rw [(r.boundary l).2,f,e] at c
  obtain ⟨d⟩ := c
  exact path_of_deformation (A:=r.decoded b) _ _ d.toDeformation d.fixed

end Reading
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
