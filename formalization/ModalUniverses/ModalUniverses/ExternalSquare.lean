import ModalUniverses.InternalIdentity

/-! Instantiate the heterogeneous square at arbitrary sections in a
Reedy model. The resulting theorems can be used without a raw term,
a syntactic context or a derivation as input. -/
namespace RSTT.ModalSTT.Directed.Data
open Universe

def Γ := Raw.atom 11
def A := Raw.atom 12
def B := Raw.atom 13
def X := Raw.atom 14
def K := Raw.atom 15
def ElA := Raw.pull Γ base A Points
def ElB := Raw.pull Γ base B Points
def Out := Raw.pull (.ext Γ ElA) Γ (.drop Γ ElA) ElB

inductive Signature : ModalTheory where
| prior {j} : Inputs j → Signature j
| context : Signature (.c Γ)
| source : Signature (.s Γ base A)
| target : Signature (.s Γ base B)
| point : Signature (.m Γ ElA X)
| map : Signature (.m (.ext Γ ElA) Out K)

theorem d : Scope Signature Γ :=
  ⟨.hyp .context,.hyp (.prior (.prior (.base .s))),.hyp (.prior (.prior (.base .points))),
    .hyp (.prior .interval),fun i => .hyp (.prior (.endpt i))⟩

def source : Code d := ⟨A,.hyp .source⟩
def target : Code d := ⟨B,.hyp .target⟩
def x : Pt source := ⟨X,.hyp .point⟩
def k : Map source target := ⟨K,.hyp .map⟩
def t : Operation Signature := .poly d (f:=op) (.hyp (.prior (.prior .operation)))

theorem regularSignature : Regular Signature := by
  intro j h
  cases h with
  | prior p => exact presupposes (Directed.regular _ p) (fun _ => Signature.prior)
  | context => trivial
  | source | target => exact ⟨d.c,d.b⟩
  | point => exact source.type
  | map => exact Derives.pull (.ext d.c source.type) d.c (.drop d.c source.type) target.type

theorem proof : Proves Signature Γ (square t k x) := naturality t k x

end RSTT.ModalSTT.Directed.Data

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
set_option maxHeartbeats 180000
set_option maxRecDepth 5200
namespace Internal
open Directed.Data
variable (G : World.{u+1}) (a b : Hom G.obj Spaces.{u})
    (x : Val (space G a)) (k : Parameter.Field (space G a) (space G b))
    (f : Val poly.{u})

def addr (c : Hom G.obj Spaces.{u}) : Arr G base :=
  Sec.extend (terminalMap G.obj) (nameS G c)

def args : Nat → Value.{u+1}
| 11 => .c G
| 12 => .s G base (addr G a)
| 13 => .s G base (addr G b)
| 14 => .m G (space G a) x
| 15 => .m (G.extend (space G a)) _ k
| _ => .bad

local notation "m" => args G a b x k
local notation "ev" => eval (inputs f m)

theorem source_eval : ev ElA = .t G (space G a) := by
  change run .pull [.c G,ev Universe.base,.s G base (addr G a),.t base points] = _
  rw [base_eval,run_pull]; rfl
theorem target_eval : ev ElB = .t G (space G b) := by
  change run .pull [.c G,ev Universe.base,.s G base (addr G b),.t base points] = _
  rw [base_eval,run_pull]; rfl
theorem ext_eval : ev (.ext Γ ElA) = .c (G.extend (space G a)) := by
  change run .ext [.c G,ev ElA] = _
  rw [source_eval,run_ext]
theorem out_eval : ev Out =
    .t (G.extend (space G a)) ((space G b).pull (space G a).projection) := by
  change run .pull [ev (.ext Γ ElA),.c G,run .drop [.c G,ev ElA],ev ElB] = _
  rw [ext_eval,source_eval,target_eval,run_drop,run_pull]; rfl

theorem open_model : Models Directed.Data.Signature (inputs f m) := by
  intro j h
  cases h with
  | prior p => exact model f m _ p
  | context => exact Holds.c G
  | source => simp only [Fact.map,base_eval]; exact Holds.s G base (addr G a)
  | target => simp only [Fact.map,base_eval]; exact Holds.s G base (addr G b)
  | point => simp only [Fact.map,source_eval]; exact Holds.m G _ x
  | map => simp only [Fact.map,ext_eval,out_eval]; exact Holds.m (G.extend (space G a)) _ k

theorem open_reading : Reading (inputs f m) d G :=
  ⟨open_model G a b x k f,codes f m,rfl,ends f m,rfl⟩

def actAt (c : Hom G.obj Spaces.{u}) (y : Val (space G c)) : Val (space G c) :=
  (twice f).pull (Sec.extend (addr G c) y)

def send (y : Val (space G a)) : Val (space G b) := k.pull (Split.graph y)

theorem act_eval {c : Hom G.obj Spaces.{u}} {s y}
    (hs : ev s = .s G base (addr G c)) (v : Val (space G c))
    (hy : ev y = .m G (space G c) v) :
    ev (.term Γ Universe.ctx (.pair Γ Universe.base s Universe.Points y)
      Universe.fiber (Universe.body Universe.op)) = .m G (space G c) (actAt G f c v) := by
  change run .term [.c G,ev Universe.ctx,run .pair [.c G,ev Universe.base,
    ev s,.t base points,ev y],ev Universe.fiber,ev (Universe.body Universe.op)] = _
  rw [ctx_eval,base_eval,hs,hy,fiber_eval,body_eval]
  erw [run_pair G base (addr G c) points v,run_term]
  rfl

theorem send_eval {y} (v : Val (space G a)) (hy : ev y = .m G (space G a) v) :
    ev (.term Γ (.ext Γ ElA) (.graph Γ ElA y) Out K) = .m G (space G b) (send G a b k v) := by
  change run .term [.c G,ev (.ext Γ ElA),run .graph [.c G,ev ElA,ev y],
    ev Out,.m (G.extend (space G a)) _ k] = _
  rw [ext_eval,source_eval,hy,out_eval,run_graph,run_term]; rfl

/-- A section in the path display for arbitrary space-valued
families, maps and operations. All can vary along the entire base. -/
theorem square : Nonempty (TypeOver.identity (space G b)
    (actAt G f b (send G a b k x)) (send G a b k (actAt G f a x))).Value := by
  refine Reading.section_of (g:=Γ) (ρ:=inputs f m) (G:=G) rfl ?_
    ((open_reading G a b x k f).transfer Directed.Data.proof)
  have y := send_eval G a b x k f (y:=X) x rfl
  have z := act_eval G a b x k f (s:=A) (y:=X) rfl x rfl
  have l := act_eval G a b x k f (s:=B) rfl _ y
  have w := send_eval G a b x k f _ z
  change run .path [.c G,ev ElB,ev (t.apply (Directed.Data.k.app Directed.Data.x)).val,
    ev (Directed.Data.k.app (t.apply Directed.Data.x)).val] = _
  have h₁ : ev (t.apply (Directed.Data.k.app Directed.Data.x)).val =
      .m G (space G b) (actAt G f b (send G a b k x)) := l
  have h₂ : ev (Directed.Data.k.app (t.apply Directed.Data.x)).val =
      .m G (space G b) (send G a b k (actAt G f a x)) := w
  rw [target_eval,h₁,h₂,run_path]

theorem act_map (v : Val (space G b)) :
    (self (twice f)).comp v.map = (actAt G f b v).map := by
  have hp : genericPoint.comp v.map = Sec.extend (addr G b) v :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (Hom.at v.lies z))) rfl)
  change (twice f).map.comp (genericPoint.comp v.map) = _
  rw [hp]; rfl

theorem relative (v w : Val (space G b))
    (p : Nonempty (TypeOver.identity (space G b) v w).Value) :
    Nonempty (Pointed.Relative b v.map w.map) := by
  obtain ⟨z⟩ := p
  obtain ⟨h,over⟩ := deformation_of_path (A:=space G b) (x:=v) (y:=w) z
  exact ⟨⟨h,over⟩⟩

theorem natural : Nonempty (Pointed.Relative b
    ((self (twice f)).comp (send G a b k x).map)
    (send G a b k (actAt G f a x)).map) := by
  rw [act_map G b f (send G a b k x)]
  exact relative G b _ _ (square G a b x k f)

end Internal
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
