import ModalUniverses.Directed

/-! Relative interpretation of interval binders, maps and the line
classifying a map. All input expressions use the original evaluator. -/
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
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}} {G : World.{u+1}}
    {D : Scope th g}

structure Reading (ρ : Nat → Value.{u+1}) (D : Scope th g) (G : World.{u+1}) : Prop where
  model : Models th ρ
  codes : InterpretsCodes ρ
  interval : eval ρ I = .t empty intervalType
  ends : ∀ i, eval ρ (vertex i) = .m empty intervalType (endTerm i)
  context : eval ρ g = .c G

namespace Reading
variable (r : Reading ρ D G)
local notation "ev" => eval ρ

include r in
theorem sub {h d f : Raw} {H K : World.{u+1}}
    (t : Derives th (.s h d f)) (e : ev h = .c H) (z : ev d = .c K) :
    ∃ u : Arr H K, ev f = .s H K u := by
  have q := sound r.model t
  simp only [Fact.map,e,z] at q
  generalize ev f = v at q ⊢
  cases q
  exact ⟨_,rfl⟩

include r in
theorem term {h d x : Raw} {H : World.{u+1}} {A : Fam H}
    (t : Derives th (.m h d x)) (e : ev h = .c H) (z : ev d = .t H A) :
    ∃ u : Val A, ev x = .m H A u := by
  have q := sound r.model t
  simp only [Fact.map,e,z] at q
  generalize ev x = v at q ⊢
  cases q
  exact ⟨_,rfl⟩

include r in
theorem base_eval : ev Universe.base = .c base := by
  change run .ext [run .empty [],ev Universe.S] = _
  rw [r.codes.stype, run_empty,run_ext]

def address (a : Code D) : Arr G base := (r.sub a.typed r.context r.base_eval).choose
def name (a : Code D) := points.name.comp (r.address a)
def decoded (a : Code D) := space G (r.name a)

theorem address_eval (a : Code D) : ev a.sub = .s G base (r.address a) :=
  (r.sub a.typed r.context r.base_eval).choose_spec

theorem el_eval (a : Code D) : ev a.el = .t G (r.decoded a) := by
  change run .pull [ev g,ev Universe.base,ev a.sub,ev Universe.Points] = _
  rw [r.context,r.base_eval,r.address_eval,r.codes.pts,run_pull]; rfl

variable {a b : Code D}
def point (x : Pt a) : Val (r.decoded a) := (r.term x.typed r.context (r.el_eval a)).choose
theorem point_eval (x : Pt a) : ev x.val = .m G (r.decoded a) (r.point x) :=
  (r.term x.typed r.context (r.el_eval a)).choose_spec

theorem ext_eval (a : Code D) : ev (.ext g a.el) = .c (G.extend (r.decoded a)) := by
  change run .ext [ev g,ev a.el] = _
  rw [r.context,r.el_eval,run_ext]

theorem target_eval (a b : Code D) : ev (target a b) =
    .t (G.extend (r.decoded a)) ((r.decoded b).pull (r.decoded a).projection) := by
  change run .pull [ev (.ext g a.el),ev g,run .drop [ev g,ev a.el],ev b.el] = _
  rw [r.ext_eval,r.context,r.el_eval,r.el_eval,run_drop,run_pull]; rfl

def field (k : Directed.Map a b) : Parameter.Field (r.decoded a) (r.decoded b) :=
  (r.term k.typed (r.ext_eval a) (r.target_eval a b)).choose

theorem field_eval (k : Directed.Map a b) : ev k.body =
    .m (G.extend (r.decoded a)) _ (r.field k) :=
  (r.term k.typed (r.ext_eval a) (r.target_eval a b)).choose_spec

theorem app (k : Directed.Map a b) (x : Pt a) :
    r.point (k.app x) = (r.field k).pull (Split.graph (r.point x)) := by
  have e := r.point_eval (k.app x)
  change run .term [ev g,ev (.ext g a.el),run .graph [ev g,ev a.el,ev x.val],
    ev (target a b),ev k.body] = _ at e
  rw [r.context,r.ext_eval,r.el_eval,r.point_eval,r.target_eval,r.field_eval,run_graph,
    run_term G (G.extend (r.decoded a)) (Split.graph (r.point x)) _ (r.field k)] at e
  exact eq_of_heq (Value.m.inj e.symm).2.2

/-- The generic pullback of ordinary names and the split pointed
display have different total objects. -/
def asMap (k : Directed.Map a b) : Hom (total (r.name a)) (total (r.name b)) :=
  let p := Inverse.proj (r.name a)
  let z := Sec.extend p ⟨(Inverse.decode (r.name a)).tag,(Inverse.decode (r.name a)).comm⟩
  let y := (r.field k).map.comp z
  have h : pointed.comp y = (r.name b).comp p := congrArg (fun t => Hom.comp t z) (r.field k).lies
  Sec.extend p ⟨Inverse.raw.comp y,
    (congrArg (fun f => Hom.comp f y) (Sec.var RSTT.Simplicial.Families.Universe.generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp h)⟩

theorem asMap_over (k : Directed.Map a b) :
    (Inverse.proj (r.name b)).comp (r.asMap k) = Inverse.proj (r.name a) := rfl

theorem output_value (k : Directed.Map a b) (x : Val (r.decoded a)) :
    Pointed.output (r.asMap k) x.map x.lies = ((r.field k).pull (Split.graph x)).map := by
  let c := r.name a
  let z := Sec.extend (Inverse.proj c) ⟨(Inverse.decode c).tag,(Inverse.decode c).comm⟩
  have e : z.comp (Pointed.point c x.map x.lies) = Split.graph x :=
    Hom.ext fun w => Subtype.ext (Prod.ext rfl (Hom.at (Pointed.decode_point _ x.lies) w))
  let y := (r.field k).pull (Split.graph x)
  refine Eq.trans ?_ (Pointed.decode_point y.map y.lies)
  apply congrArg (Inverse.decode (r.name b)).tag.comp
  apply Hom.ext
  intro m n w
  exact Subtype.ext (Prod.ext rfl (congrArg Inverse.raw.app
    (congrArg (r.field k).map.app (Hom.at e w))))

theorem output (k : Directed.Map a b) (x : Pt a) :
    Pointed.output (r.asMap k) (r.point x).map (r.point x).lies = (r.point (k.app x)).map := by
  rw [r.app]
  exact r.output_value k (r.point x)

include r in
theorem cyl_eval : ev (cyl g) = .c (cylinder G) := by
  change run .ext [ev g,run .pull [ev g,run .empty [],run .terminal [ev g],ev I]] = _
  rw [r.context,r.interval,run_empty,run_terminal,run_pull,run_ext]; rfl

include r in
theorem face_eval (i : Fin 2) :
    ev (Directed.face g i) = .s G (cylinder G) ((insertI G).comp (pinAt G.obj i)) := by
  change run .graph [ev g,run .pull [ev g,run .empty [],run .terminal [ev g],ev I],
    run .term [ev g,run .empty [],run .terminal [ev g],ev I,ev (vertex i)]] = _
  rw [r.context,r.interval,r.ends,run_empty,run_terminal,run_pull,run_term,run_graph]; rfl

def trace (l : Line a b) : Hom G.obj (Transport.Lines Spaces.{u}) :=
  match l with
  | .glue k => curry (Inverse.line (r.asMap k) (r.asMap_over k))
  | .bind _ t _ _ =>
    let z := (r.sub t r.cyl_eval r.base_eval).choose
    curry (points.name.comp (z.comp (insertI G)))

theorem boundary (l : Line a b) :
    (atEnd _ 0).comp (r.trace l) = r.name a ∧ (atEnd _ 1).comp (r.trace l) = r.name b := by
  cases l with
  | glue k => exact ⟨(at_curry _ _).trans (Inverse.initial _ _),
      (at_curry _ _).trans (Inverse.final _ _)⟩
  | bind l t e₀ e₁ =>
    let z := (r.sub t r.cyl_eval r.base_eval).choose
    have hz : ev l = .s (cylinder G) base z := (r.sub t r.cyl_eval r.base_eval).choose_spec
    have at_i (i : Fin 2) (c : Code D)
        (h : Derives th (.eq (.compose g (cyl g) Universe.base (Directed.face g i) l) c.sub)) :
        z.comp ((insertI G).comp (pinAt G.obj i)) = r.address c := by
      have e := Holds.equal (sound r.model h)
      change run .compose [ev g,ev (cyl g),ev Universe.base,ev (Directed.face g i),ev l] = ev c.sub at e
      rw [r.context,r.cyl_eval,r.base_eval,r.face_eval,hz,r.address_eval,run_compose] at e
      exact eq_of_heq (Value.s.inj e).2.2
    exact ⟨(at_curry _ _).trans (congrArg points.name.comp (at_i 0 a e₀)),
      (at_curry _ _).trans (congrArg points.name.comp (at_i 1 b e₁))⟩

theorem directed (a b : Code D) :
    Nonempty (CodesModel.directed.pull (pair (r.name a) (r.name b))).Value :=
  directed_at G _ _

end Reading
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
