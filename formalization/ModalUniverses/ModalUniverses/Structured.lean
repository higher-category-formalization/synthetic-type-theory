import ModalUniverses.Transfer
import ModalSTT.TwoBinders

/-!
# Spaces with a family of distinguished points

A polymorphic operation is a section over the actual space of such
structures. Its action on the distinguished points is forced by the
common directed line. No preservation law is included in the section.
-/

namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel.Structured
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse Transport

universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

/-- A code and one point of its fiber for each index. The tuple varies
in both directions of the bisimplicial set. -/
def tuples (ι : Type v) : Double.{max (u+1) v} where
  level m n := { z : Spaces.{u}.level m n × (ι → Marked.{u}.level m n) //
    ∀ i, pointed.app (z.2 i) = z.1 }
  pull a b z := ⟨(Spaces.pull a b z.val.1,fun i => Marked.pull a b (z.val.2 i)), by
    intro i
    rw [pointed.nat, z.property]⟩
  id z := Subtype.ext (Prod.ext (Spaces.id _) (funext fun _ => Marked.id _))
  comp a b c d z := Subtype.ext (Prod.ext (Spaces.comp a b c d _)
    (funext fun _ => Marked.comp a b c d _))

def code (ι : Type v) : Hom (tuples ι) Spaces.{u} :=
  ⟨fun z => z.val.1,fun _ _ _ => rfl⟩

def slot {ι : Type v} (i : ι) : Sec pointed.{u} (code ι) :=
  ⟨⟨fun z => z.val.2 i,fun _ _ _ => rfl⟩, Hom.ext fun z => z.property i⟩

variable {ι : Type v} {P : Double.{w}} {Γ Δ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}

def pack (x : ι → Sec pointed a) : Hom Γ (tuples ι) where
  app z := ⟨(a.app z,fun i => (x i).map.app z),fun i => Hom.at (x i).lies z⟩
  nat f g z := Subtype.ext (Prod.ext (a.nat f g z) (funext fun i => (x i).map.nat f g z))

theorem unpack (x : ι → Sec pointed a) (i : ι) :
    (slot i).pull (pack x) = x i := rfl

theorem pack_unique (v : Hom Γ (tuples ι)) :
    pack (fun i => (slot i).pull v) = v := rfl

/-- P is an independent parameter. It stays fixed while the space changes. -/
abbrev Operation (ι : Type v) (P : Double.{w}) :=
  Sec pointed.{u} ((code ι).comp (snd P (tuples ι)))

def applyOp (t : Operation.{u} ι P) (p : Hom Γ P) (x : ι → Sec pointed a) :
    Sec pointed a := t.pull (pair p (pack x))

theorem applyOp_pull (t : Operation.{u} ι P) (p : Hom Γ P) (x : ι → Sec pointed a)
    (f : Hom Δ Γ) :
    (applyOp t p x).pull f = applyOp t (p.comp f) (fun i => (x i).pull f) := rfl

def projection (P : Double.{w}) (i : ι) : Operation.{u} ι P :=
  (slot i).pull (snd P _)

theorem projection_apply (p : Hom Γ P) (x : ι → Sec pointed a) (i : ι) :
    applyOp (projection P i) p x = x i := rfl

/-- A dependent line over the specified base, retaining both endpoints. -/
def Along (l : Hom Γ (Lines Spaces.{u})) (x : Sec pointed a) (y : Sec pointed b) : Prop :=
  ∃ r : Hom Γ (Lines Marked.{u}), (postAt intervalObject pointed).comp r = l ∧
    (atEnd _ 0).comp r = x.map ∧ (atEnd _ 1).comp r = y.map

theorem pack_at {l : Hom Γ (Lines Spaces.{u})} (z : ι → Sec pointed (uncurry l))
    (i : Fin 2) (x : ι → Sec pointed a) (hl : (atEnd _ i).comp l = a)
    (e : ∀ j, (z j).map.comp (pinAt Γ i) = (x j).map) :
    (pack z).comp (pinAt Γ i) = pack x :=
  Hom.ext fun v => Subtype.ext (Prod.ext (Hom.at hl v) (funext fun j => Hom.at (e j) v))

/-- One line for all inputs makes a line for the output. Every coordinate
keeps its prescribed endpoints, and the external parameter stays fixed. -/
theorem apply_along (t : Operation.{u} ι P) (p : Hom Γ P)
    {l : Hom Γ (Lines Spaces.{u})}
    (h₀ : (atEnd _ 0).comp l = a) (h₁ : (atEnd _ 1).comp l = b)
    {x : ι → Sec pointed a} {y : ι → Sec pointed b}
    (h : ∀ i, Along l (x i) (y i)) :
    Along l (applyOp t p x) (applyOp t p y) := by
  unfold Along at h
  choose r hr r₀ r₁ using h
  let z : ι → Sec pointed (uncurry l) :=
    fun i => ⟨uncurry (r i),congrArg uncurry (hr i)⟩
  let v := applyOp t (p.comp (fst _ _)) z
  have endAt (i : Fin 2) {c : Hom Γ Spaces.{u}} (w : ι → Sec pointed c)
      (hl : (atEnd _ i).comp l = c) (e : ∀ j, (atEnd _ i).comp (r j) = (w j).map) :
      (atEnd _ i).comp (curry v.map) = (applyOp t p w).map := by
    refine (at_curry _ i).trans ?_
    exact congrArg (fun d => t.map.comp (pair p d)) (pack_at z i w hl e)
  exact ⟨curry v.map, (congrArg curry v.lies).trans (curry_uncurry _),
    endAt 0 x h₀ r₀, endAt 1 y h₁ r₁⟩

variable (f : Hom (total a) (total b)) (hf : (Inverse.proj b).comp f = Inverse.proj a)

def send (x : Sec pointed a) : Sec pointed b where
  map := Pointed.output f x.map x.lies
  lies := by
    exact (congrArg (fun k => Hom.comp k (f.comp (Pointed.point a x.map x.lies)))
      (Inverse.decode b).comm).trans
      (congrArg (fun k => b.comp (Hom.comp k (Pointed.point a x.map x.lies))) hf)

theorem realize (x : Sec pointed a) :
    Along (curry (Inverse.line f hf)) x (send f hf x) :=
  Pointed.realizing f hf x.map x.lies

/-- Every parametrized operation commutes up to a vertical homotopy
over the target code with every map of decoded spaces over Γ. -/
theorem natural (t : Operation.{u} ι P) (p : Hom Γ P) (x : ι → Sec pointed a) :
    Nonempty (Pointed.Relative b (applyOp t p (fun i => send f hf (x i))).map
      (send f hf (applyOp t p x)).map) := by
  have h₀ := (at_curry (Inverse.line f hf) 0).trans (Inverse.initial f hf)
  have h₁ := (at_curry (Inverse.line f hf) 1).trans (Inverse.final f hf)
  obtain ⟨r,hr,r₀,r₁⟩ := apply_along t p h₀ h₁ (fun i => realize f hf (x i))
  obtain ⟨s,hs,s₀,s₁⟩ := realize f hf (applyOp t p x)
  have d := Pointed.compare hr hs (r₀.trans s₀.symm)
  rw [h₁,r₁,s₁] at d
  exact d

/-- Changing the first endpoint of an identity by based J. The motive
sees the entire new point in the two-binder telescope. -/
def changeFirst {G : World.{u}} {T : Fam G} {x y z : Val T}
    (h : Val (TypeOver.identity T x y)) (k : Val (TypeOver.identity T x z)) :
    Val (TypeOver.identity T y z) :=
  let m := TypeOver.identity (T.pull (World.proj T)) (World.top T)
    (z.pull (World.proj T))
  let C := m.pull (World.proj (TwoBinders.second G T x))
  (TwoBinders.eliminate G T x C k).pull (TwoBinders.atPath G T x y h)

variable {G : World.{u+1}} {c d : Hom G.obj Spaces.{u}}

/-- Congruence in all coordinates simultaneously. The witnesses may
be paths in the chosen split identity display of the ambient theory. -/
theorem congruent (t : Operation.{u} ι P) (p : Hom G.obj P)
    {x y : ι → Sec pointed d}
    (e : ∀ i, Nonempty (TypeOver.identity (space G d) (x i) (y i)).Value) :
    Nonempty (TypeOver.identity (space G d) (applyOp t p x) (applyOp t p y)).Value := by
  choose h fixed using fun i =>
    deformation_of_path (A := space G d) (x := x i) (y := y i) (e i).some
  let z : ι → Sec pointed (d.comp (fst _ Vertical.interval)) :=
    fun i => ⟨(h i).run,fixed i⟩
  let v := applyOp t (p.comp (fst _ _)) z
  have atV (i : Fin 2) (w : ι → Sec pointed d)
      (hw : ∀ j, (h j).run.comp (V.endpoint _ i) = (w j).map) :
      v.map.comp (V.endpoint _ i) = (applyOp t p w).map := by
    have eq : (pack z).comp (V.endpoint _ i) = pack w :=
      Hom.ext fun a => Subtype.ext (Prod.ext rfl (funext fun j => Hom.at (hw j) a))
    exact congrArg (fun l => t.map.comp (pair p l)) eq
  exact path_of_deformation (A := space G d) _ _
    ⟨v.map,atV 0 x (fun i => (h i).start),atV 1 y (fun i => (h i).finish)⟩ v.lies

/-- A morphism of spaces with distinguished points need only preserve
those points up to paths. The result lives in the same identity display. -/
theorem preserves (t : Operation.{u} ι P) (p : Hom G.obj P)
    (k : Hom (total c) (total d)) (hk : (Inverse.proj d).comp k = Inverse.proj c)
    (x : ι → Sec pointed c) (y : ι → Sec pointed d)
    (e : ∀ i, Nonempty (TypeOver.identity (space G d) (send k hk (x i)) (y i)).Value) :
    Nonempty (TypeOver.identity (space G d) (applyOp t p y)
      (send k hk (applyOp t p x))).Value := by
  obtain ⟨w⟩ := natural k hk t p x
  obtain ⟨a⟩ := path_of_deformation (A := space G d) (applyOp t p (fun i => send k hk (x i)))
    (send k hk (applyOp t p x)) w.toDeformation w.fixed
  obtain ⟨b⟩ := congruent (G := G) t p e
  exact ⟨changeFirst (G := G) (T := space G d) b a⟩

/-- Diagonal law. Use a constant family endomorphism at the given point.
No terminal code and no chosen element of the index set are needed. -/
theorem diagonal (t : Operation.{u} ι P) (p : Hom G.obj P) (x : Sec pointed c) :
    Nonempty (TypeOver.identity (space G c) (applyOp t p (fun _ => x)) x).Value := by
  let k := (Pointed.point c x.map x.lies).comp (Inverse.proj c)
  have hk : (Inverse.proj c).comp k = Inverse.proj c := rfl
  have constant (y : Sec pointed c) : send k hk y = x := Sec.ext (Pointed.decode_point _ x.lies)
  have e : (fun _ : ι => send k hk x) = fun _ => x := funext fun _ => constant _
  have h := natural k hk t p (fun _ => x)
  rw [e,constant] at h
  obtain ⟨w⟩ := h
  exact path_of_deformation (A := space G c) _ _ w.toDeformation w.fixed

section Read

open RSTT.ModalSTT RSTT.ModalSTT.Directed
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}}
    {D : Scope th g} (r : Reading ρ D G) {s t : Code D}

/-- The operation's value need not have a raw name. Compute the action
of the interpreted map on an arbitrary semantic argument. -/
theorem send_field (k : Directed.Map s t) (x : Val (r.decoded s)) :
    send (r.asMap k) (r.asMap_over k) x = (r.field k).pull (Split.graph x) :=
  Sec.ext (r.output_value k x)

/-- A proof for each named point is enough. It may use any rule in the
directed proof calculus. The conclusion applies the original evaluated k
to the operation on the full tuple. -/
theorem application (op : Operation.{u} ι P) (p : Hom G.obj P)
    (k : Directed.Map s t) (x : ι → Pt s) (y : ι → Pt t)
    (e : ∀ i, Proves th g (.path g t.el (k.app (x i)).val (y i).val)) :
    Nonempty (TypeOver.identity (r.decoded t)
      (applyOp op p (fun i => r.point (y i)))
      ((r.field k).pull (Split.graph (applyOp op p (fun i => r.point (x i)))))).Value := by
  rw [← send_field]
  apply preserves (G := G) op p (r.asMap k) (r.asMap_over k)
    (fun i => r.point (x i)) (fun i => r.point (y i))
  intro i
  have ek : send (r.asMap k) (r.asMap_over k) (r.point (x i)) = r.point (k.app (x i)) :=
    Sec.ext (r.output k (x i))
  rw [ek]
  apply Reading.section_of r.context _ (r.transfer (e i))
  change run .path [eval ρ g,eval ρ t.el,eval ρ (k.app (x i)).val,eval ρ (y i).val] = _
  rw [r.context,r.el_eval,r.point_eval,r.point_eval,run_path]
  rfl

end Read

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel.Structured
