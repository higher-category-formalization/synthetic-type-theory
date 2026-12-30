import TinyInterval

/-! The comparison sieve of the square omits its generic element.
Its reflection recovers the whole square. -/
namespace TinyInterval.ReflectionExample
open Cell Reflection

abbrev square : Cell := ⟨2,0⟩
abbrev pieces := sieve square

def inclusion : Map pieces (represent square) := ⟨fun _ a => a.val,fun _ _ => rfl⟩

theorem missing : ¬ Probe (ident square) := by
  intro h
  have e := (probe_iff _).mp h (((),true),false) (((),false),true)
  rcases e with l | r
  · exact Bool.false_ne_true (l.1.2 rfl)
  · exact Bool.false_ne_true (r.2 rfl)

def fill : Map (represent square) (L pieces) :=
  element (X:=L pieces) (P:=square) ((unitPlus (plus pieces)).app square (Map.ident pieces))

theorem fill_on : fill.comp inclusion = eta pieces := rfl

noncomputable def recover : Map (L pieces) (represent square) :=
  (universal (local_cube 2) inclusion).choose

theorem restrict : recover.comp (eta pieces) = inclusion :=
  (universal (local_cube 2) inclusion).choose_spec.1

theorem onto_square : recover.comp fill = Map.ident (represent square) := by
  apply Map.ext
  intro P a
  apply (local_cube 2).separated
  refine Map.ext fun Q f => ?_
  refine ((recover.comp fill).natural f.val a).symm.trans ?_
  exact congrArg (fun g : Map pieces (represent square) =>
    g.app Q ⟨f.val ≫ a,f.property.post a⟩) restrict

theorem inverse : fill.comp recover = Map.ident (L pieces) := by
  apply determination (local_L pieces).separated
  apply determination (local_L pieces).separated
  exact (congrArg fill.comp restrict).trans fill_on

theorem added : ¬ ∃ x, (eta pieces).app square x = fill.app square (ident square) := by
  rintro ⟨x,h⟩
  have e : x.val = ident square :=
    (congrArg (fun k : Map pieces (represent square) => k.app square x) restrict.symm).trans
    ((congrArg (recover.app square) h).trans
      (congrArg (fun k : Map (represent square) (represent square) =>
        k.app square (ident square)) onto_square))
  exact missing (e ▸ x.property)

theorem nonlocal : ¬ Simplicial pieces := by
  intro h
  obtain ⟨x,e,_⟩ := simplicial_iff.mp h square (Map.ident pieces)
  have w : (eta pieces).app square x = fill.app square (ident square) :=
    (congrArg ((unitPlus (plus pieces)).app square) e).trans ((L pieces).res_id _).symm
  exact added ⟨x,w⟩

end TinyInterval.ReflectionExample
