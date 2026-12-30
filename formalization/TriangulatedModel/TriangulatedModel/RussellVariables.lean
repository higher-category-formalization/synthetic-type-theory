import TriangulatedModel.Russell

/-!
# Open Russell variables

A declaration of a variable at the universe is interpreted by the
comprehension of the universe. Decoding the variable under another
binder gives the weakened family. In particular based induction works
in the open context of an arbitrary small type and one of its elements.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction Scope
open FlatParameters (Env Judges)
open TT (Expr)
namespace Russell
variable {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr} {A : Family X}

theorem Elab.read {i : Nat} (e : g.Entry i .plain a) {v : A.Value}
    (w : Frame.atEntry G e = ⟨A.d,v.val⟩) : Elab (.tm G (.var i) a A v) := by
  have d := Elab.var (G := G) e
  rw [w] at d
  obtain ⟨D,f⟩ := A
  obtain ⟨x,t⟩ := v
  change X ⟶ D.E at x
  change x ≫ D.p = f at t
  subst f
  exact d

theorem last (G : Frame g X) (a : Expr) (A : Family X)
    (e : (g.bind a).Entry 0 .plain (a.wk 0)) :
    Frame.atEntry (G.snoc .plain .one A) e = ⟨A.d,A.coord⟩ := by
  apply congrArg (Element.mk A.d)
  change (key (LICS.Mode.refl .plain)).app _ ≫ A.coord = A.coord
  rw [key_id,NatTrans.id_app,Category.id_comp]

theorem Elab.newest (G : Frame g X) (a : Expr) (A : Family X) :
    Elab (.tm (g := g.bind a) (G.snoc .plain .one A) (.var 0) (a.wk 0) A.again A.var) :=
  Elab.read (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩) (last G a A _)

theorem Elab.identity {h : A.d.Bounded} (e : Elab (.ty G a A h)) :
    Elab (.tm G (.bind .lam a (.var 0)) (a.fn a) (A.pi A.again) (A.lam A.again A.var)) :=
  e.lam (Elab.newest G a A)

theorem Elab.classify {h : A.d.Bounded} (e : Elab (.ty G a A h)) :
    ∃ t : (universeType X).Value, Elab (.tm G a (.univ 0) (universeType X) t) ∧
      Elab (.ty G a (Context.decode t) Display.decode_bounded) ∧
      IsPullback (A.coord ≫ A.d.tag h) A.projection Universe.generic t.val :=
  ⟨A.classify h,e.name,e.name.decode,A.classified h⟩

abbrev types (G : Frame g X) : Frame (g.bind (.univ 0)) (universeType X).total :=
  G.snoc .plain .one (universeType X)

abbrev variableCode (X : Cubes.{u+1}) := code (universeType X).coord
abbrev variableType (X : Cubes.{u+1}) := decode (variableCode X)

theorem Elab.variableCode (G : Frame g X) :
    Elab (.tm (g := g.bind (.univ 0)) (types G) (.var 0) (.univ 0)
      (universeType _) (Russell.variableCode X)) :=
  Elab.read (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩) (last G (.univ 0) _ _)

theorem Elab.variableType (G : Frame g X) :
    Elab (.ty (g := g.bind (.univ 0)) (types G) (.var 0) (Russell.variableType X)
      Display.decode_bounded) := (Elab.variableCode G).decode

abbrev pointed (g : Env) := (g.bind (.univ 0)).bind (.var 0)
abbrev points (G : Frame g X) : Frame (pointed g) (variableType X).total :=
  (types G).snoc .plain .one (variableType X)

theorem Elab.weakened (G : Frame g X) :
    Elab (.ty (g := Russell.pointed g) (points G) (.var 1) (Russell.variableType X).again
      Display.decode_bounded) := by
  let p := (Russell.variableType X).projection
  let e : (g.bind (.univ 0)).Entry 0 .plain (.univ 0) := Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  let e' : (pointed g).Entry 1 .plain (.univ 0) := Env.entry_succ.mpr ⟨_,e,rfl⟩
  have h : Frame.atEntry (points G) e' =
      (Frame.atEntry (types G) e).pull p := rfl
  rw [show Frame.atEntry (types G) e = ⟨(universeType X).d,(universeType X).coord⟩
      from last G (.univ 0) _ _] at h
  exact (Elab.read (G := points G) (A := universeType _)
    (v := change (Russell.variableCode X) p) e' h).decode

theorem Elab.point (G : Frame g X) :
    Elab (.tm (g := Russell.pointed g) (points G) (.var 0) (.var 1) (Russell.variableType X).again
      (Russell.variableType X).var) :=
  Elab.newest (types G) (.var 0) _

theorem Elab.pointed (e : Elab (.ctx G)) : Elab (.ctx (g := Russell.pointed g) (points G)) := by
  have t : Elab (.ctx (g := g.bind (.univ 0)) (types G)) := Elab.typeVar .plain e
  exact Elab.snoc (μ := .plain) (a := .var 0) (A := Russell.variableType X)
    (h := Display.decode_bounded) t (by rw [plain_lock]; exact Elab.variableType G)

theorem Elab.induction (G : Frame g X) :
    Elab (.tm (g := Russell.pointed g) (points G) (.two (.ind 0) (.var 1) (.var 0))
      (FlatParameters.indType 0 (.var 1) (.var 0))
      ((Russell.variableType X).again.indType (Russell.variableType X).var)
      ((Russell.variableType X).again.indTerm (Russell.variableType X).var)) :=
  (Elab.weakened G).ind (Elab.point G)

end Russell
end RSTT.Triangulated.Context
