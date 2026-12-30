import OpenReedy.Criteria

/-!
# Comparing names by comparing their term arguments

The parameter map is determined by the point map and components in
successive fibers. In particular the proof works with a genuinely
dependent telescope and an arbitrary display at the head.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Descent.Access
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}

theorem Determined.values {z} (h : Determined (@t) z)
    (w : WF B.cube B.faces) {a : Tm sig n m} (j : close a = z)
    {T : FamilyAt X} {s r : T.Value}
    (x : Eval (@t) e a (T.elem s)) (y : Eval (@t) e a (T.elem r)) : s = r :=
  Tagged.Ty.elem_inj (h w j x y ((T.elem_type s).trans (T.elem_type r).symm))

theorem Named.slot {R : Arity sig} {i : Nat} {η : PSub sig R.n n} {τ : TSub sig n R.m m}
    (a : L[i]? = some R) {T} (y : Named (@t) e (.symbol i η τ) T) :
    ∃ g : Hom X (t a).space, T = (t a).atMap i g ∧ Goes (t a).args e η g ∧
      ∀ j, Eval (@t) e (τ j) (((t a).args.vars j).pull g) := by
  generalize h : (Ty.symbol i η τ) = C at y
  cases y with
  | symbol b p v =>
    have k := (Ty.symbol.inj h).2.2.1
    subst i
    rw [b] at a
    cases a
    cases h
    exact ⟨_,rfl,p,v⟩
  | _ => cases h

theorem closed_bind (P : Ty sig n (m+1)) :
    (((P.ps (fun _ => .unit)).sub (TSub.lift (fun _ => .unit))).sub (.one .unit) :
      Ty sig 0 0) = closedType P := by
  rw [Ty.sub_comp]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem closed_shape (P : Ty sig (n+1) m) :
    (((P.ps (PSub.lift (fun _ => .unit))).sub (TSub.ps .weaken (fun _ => .unit))).ps
      (.single .unit) : Ty sig 0 0) = closedType P := by
  have k : PSub.comp (PSub.lift (fun _ : Fin n => (.unit : Point sig 0))) (.single .unit) =
      (fun _ => .unit) := by funext i; cases i using Fin.cases <;> rfl
  rw [← Ty.point_sub, Ty.ps_comp,k]
  rfl

theorem closed_boundary (P : Tm sig (n+1) m) :
    (((P.ps (PSub.lift (fun _ => .unit))).sub (TSub.ps .weaken (fun _ => .unit))).ps
      (.single .unit) : Tm sig 0 0) = close P := by
  have k : PSub.comp (PSub.lift (fun _ : Fin n => (.unit : Point sig 0))) (.single .unit) =
      (fun _ => .unit) := by funext i; cases i using Fin.cases <;> rfl
  rw [← Tm.point_sub, Tm.ps_comp,k]
  rfl

theorem Named.unique {A T V} (x : Named (@t) e A T) (y : Named (@t) e A V)
    (w : WF B.cube B.faces) (h : Contents (@t) A) : T = V := by
  induction x using Named.rec (motive_2 := fun _ _ _ _ => True) with
  | symbol a p v _ =>
    obtain ⟨g,rfl,q,u⟩ := y.slot a
    have eq := (t a).joint (p.unique q) (fun j b => h (.arg j) w rfl (v j) (u j) b)
    cases eq
    rfl
  | path _ s z d _ _ =>
    cases y with
    | path a s' z' =>
      cases d a w (fun r => h (.carrier r))
      cases Determined.values (h .lhs) w rfl s s'
      cases Determined.values (h .rhs) w rfl z z'
      rfl
  | pi _ _ d c =>
    cases y with
    | pi a b =>
      cases d a w (fun r => h (.dom r))
      cases c b w (fun r => h (.cod (by rw [closed_bind]; exact r)))
      rfl
  | sigma _ _ d c =>
    cases y with
    | sigma a b =>
      cases d a w (fun r => h (.fst r))
      cases c b w (fun r => h (.snd (by rw [closed_bind]; exact r)))
      rfl
  | @ext _ _ B _ _ _ φ ψ P a _ i _ _ s d _ =>
    cases y with
    | ext j b z =>
      cases d b (BaseMap.enter (B := B) w ψ).wf (fun r => h (.ext (by rw [closed_shape]; exact r)))
      cases Determined.values (h .boundary) (BaseMap.enter (B := B) w φ).wf (closed_boundary a).symm s z
      rfl
  | _ => first | trivial | cases y; rfl
end
end RSTT.Simplicial.Split.Open
