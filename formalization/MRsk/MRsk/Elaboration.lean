import MRsk.Parser
import MRsk.Checker

/-!
# A closed dependency graph for the identity excerpt

The public names and their order are fixed by this profile. Local names
are free to vary. In a scope we forbid shadowing, including across the
point and term namespaces. The two arguments of hom are *not* identified
until its use in the third declaration.
-/

namespace MRsk

/-- One complete UTF-8 fragment per declaration. -/
structure Bytes where
  shape : ByteArray
  hom : ByteArray
  identity : ByteArray
  deriving DecidableEq

structure Source where
  shape : List Char
  hom : List Char
  identity : List Char

def Source.bytes (s : Source) : Bytes :=
  ⟨(String.ofList s.shape).toUTF8, (String.ofList s.hom).toUTF8,
    (String.ofList s.identity).toUTF8⟩

/-- The grammar checks all keywords, universe annotations and the two
guard constants. Here we check every occurrence in the annotations and
guards, leaving the three term occurrences for ordinary lookup. -/
def Scope (r : ProgramSyntax) : Prop :=
  let h := r.hom
  let i := r.identity
  let globals := [r.shape.name, h.name, i.name]
  r.shape.name = "Δ¹" ∧ h.name = "hom" ∧ i.name = "id-hom" ∧
  r.shape.point ∉ globals ∧
  (h.typeParam :: h.leftParam :: h.rightParam :: h.point :: globals).Nodup ∧
  h.paramType = h.typeParam ∧ h.shape = r.shape.name ∧
  h.codomain = h.typeParam ∧ h.leftPoint = h.point ∧ h.rightPoint = h.point ∧
  (i.typeParam :: i.param :: i.point :: globals).Nodup ∧
  i.paramType = i.typeParam ∧ i.hom = h.name ∧ i.typeArg = i.typeParam ∧
  i.leftArg = i.param ∧ i.rightArg = i.param

instance (r : ProgramSyntax) : Decidable (Scope r) := by
  unfold Scope
  dsimp only
  infer_instance

/-- de Bruijn index 0 is the most recently introduced term variable. -/
def HomSyntax.nameAt (h : HomSyntax) (k : Fin 2) : String :=
  if k = 0 then h.rightParam else h.leftParam

structure Resolves (r : ProgramSyntax) (p : Program) : Prop where
  scope : Scope r
  left : r.hom.leftValue = r.hom.nameAt p.left
  right : r.hom.rightValue = r.hom.nameAt p.right
  body : r.identity.body = r.identity.param
  index : p.body = 0

private def lookup (h : HomSyntax) (v : String) : Option (Fin 2) :=
  if v = h.rightParam then some 0 else
  if v = h.leftParam then some 1 else none

private theorem lookup_sound {h : HomSyntax} {v : String} {k : Fin 2}
    (e : lookup h v = some k) : v = h.nameAt k := by
  unfold lookup at e
  split at e
  · cases e
    assumption
  · split at e
    · cases e
      exact ‹v = h.leftParam›
    · contradiction

def resolve (r : ProgramSyntax) : Option Program :=
  if Scope r ∧ r.identity.body = r.identity.param then do
    let l ← lookup r.hom r.hom.leftValue
    let k ← lookup r.hom r.hom.rightValue
    return ⟨l,k,0⟩
  else none

theorem resolve_sound {r : ProgramSyntax} {p : Program} (e : resolve r = some p) :
    Resolves r p := by
  unfold resolve at e
  split at e
  · rename_i valid
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, hl, k, hk, rfl⟩ := e
    exact ⟨valid.1, lookup_sound hl, lookup_sound hk, valid.2, rfl⟩
  · contradiction

def elaborate (s : Source) : Option Program :=
  (parseChars s.shape s.hom s.identity).bind resolve

/-- Declarative reading of exactly these three fragments. -/
def Elaborates (s : Source) (p : Program) : Prop :=
  ∃ r : ProgramSyntax, Parsed (.ofList s.shape) (.ofList s.hom) (.ofList s.identity) r ∧
    Resolves r p

theorem elaborate_sound {s : Source} {p : Program} (e : elaborate s = some p) :
    Elaborates s p := by
  obtain ⟨r, h, j⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨r, parseChars_sound h, resolve_sound j⟩

private theorem lookup_index (h : HomSyntax) (d : h.leftParam ≠ h.rightParam)
    (k : Fin 2) : lookup h (h.nameAt k) = some k := by
  cases k using Fin.cases with
  | zero => simp [lookup, HomSyntax.nameAt]
  | succ j =>
    cases j using Fin.cases with
    | zero => simp [lookup, HomSyntax.nameAt, d]
    | succ k => exact Fin.elim0 k

theorem Resolves.resolve_eq {r : ProgramSyntax} {p : Program} (b : Resolves r p) :
    resolve r = some p := by
  have names := b.scope.2.2.2.2.1
  have d : r.hom.leftParam ≠ r.hom.rightParam := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp names).2).1
    exact fun e => h (List.mem_cons.mpr (.inl e))
  have ok := And.intro b.scope b.body
  rw [resolve, ite_eq_left ok, b.left, b.right, lookup_index _ d, lookup_index _ d]
  exact congrArg (fun k => some (Program.mk p.left p.right k)) b.index.symm

/-- A converse for this profile alone. It does not require general
decidability of conversion or any completeness theorem for RSTT. -/
theorem Elaborates.elaborate_eq {s : Source} {p : Program} (h : Elaborates s p) :
    elaborate s = some p := by
  obtain ⟨r,g,b⟩ := h
  have a := g.parse_eq
  rw [parse_ofList] at a
  rw [elaborate, a]
  exact b.resolve_eq

end MRsk
