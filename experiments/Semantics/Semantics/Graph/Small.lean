import Semantics.Graph.Functions

/-!
# A small family of representatives for every interpreted type

The observation graphs live one level above the point and ground data.
Every type of the current syntax has enough representatives indexed at
the smaller level. The proof precedes the construction of all functions,
so the function case needs no surjectivity assumption.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

variable {R : Relation M G}

structure Cover (R : Relation M G) where
  Index : Type (max u v)
  get : Index → Obs M G
  valid : ∀ i, R (get i) (get i)
  covers : ∀ x, R x x → ∃ i, R x (get i)

def Cover.name (c : Cover R) (x : Obs M G) (h : R x x) : c.Index :=
  choose (c.covers x h)

theorem Cover.represents (c : Cover R) (x : Obs M G) (h : R x x) :
    R x (c.get (c.name x h)) :=
  choose_spec (c.covers x h)

/-- Codes need only separate inequivalent elements. Restrict to realized
codes and choose one graph for each. -/
def Cover.ofCodes (K : Type (max u v)) (encode : ∀ x, R x x → K)
    (test : ∀ x y hx hy, encode x hx = encode y hy → R x y) : Cover R :=
  let I := {k : K // ∃ x hx, encode x hx = k}
  let graph := fun i : I => choose i.property
  let realizes := fun i : I => choose_spec i.property
  { Index := I
    get := graph
    valid := fun i => choose (realizes i)
    covers := fun x hx =>
      let i : I := ⟨encode x hx, x, hx, rfl⟩
      ⟨i, test x (graph i) hx _ (choose_spec (realizes i)).symm⟩ }

variable {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m} {P : Ty S n (m+1)}

/-- To compare two Π values, it suffices to test one representative of
each input class. The comparison then propagates to related inputs. -/
theorem on_cover (h : Good ρ γ γ (.pi A P)) (c : Cover (rel ρ γ A))
    {f g : Obs M G} (u : rel ρ γ (.pi A P) f f) (v : rel ρ γ (.pi A P) g g)
    (k : ∀ i, rel ρ (push γ (c.get i)) P (app f (c.get i)) (app g (c.get i))) :
    rel ρ γ (.pi A P) f g := by
  intro x y r
  obtain ⟨i,e⟩ := c.covers x (h.1.per.ll r)
  let p := h.1.per.trans (h.1.per.symm e) r
  have b := h.2 _ _ e
  apply b.per.trans (u _ _ e)
  rw [b.same]
  exact b.flip.per.trans (k i) (v _ _ p)

private def piCover (h : Good ρ γ γ (.pi A P)) (c : Cover (rel ρ γ A))
    (b : ∀ i, Cover (rel ρ (push γ (c.get i)) P)) :
    Cover (rel ρ γ (.pi A P)) := by
  refine Cover.ofCodes ((i : c.Index) → (b i).Index)
    (fun f hf i => (b i).name _ (hf _ _ (c.valid i))) ?_
  intro f g u v eq
  apply on_cover h c u v
  intro i
  have left := (b i).represents _ (u _ _ (c.valid i))
  have right := (b i).represents _ (v _ _ (c.valid i))
  have e := congrFun eq i
  rw [congrArg (b i).get e] at left
  have p := (h.2 _ _ (c.valid i)).per
  exact p.trans left (p.symm right)

private def sigmaCover (h : Good ρ γ γ (.sigma A P)) (c : Cover (rel ρ γ A))
    (b : ∀ i, Cover (rel ρ (push γ (c.get i)) P)) :
    Cover (rel ρ γ (.sigma A P)) := by
  refine ⟨Σ i, (b i).Index, fun j => pair (c.get j.1) ((b j.1).get j.2),
    fun j => ⟨c.valid j.1, (b j.1).valid j.2⟩, ?_⟩
  intro w hw
  obtain ⟨i,e⟩ := c.covers _ hw.1
  have q := (h.2 _ _ e).same
  have p := hw.2
  rw [q] at p
  obtain ⟨j,r⟩ := (b i).covers _ p
  exact ⟨⟨i,j⟩,e, (congrFun (congrFun q _) _).mpr r⟩

private def extCover {φ ψ : Shape I} {X : Ty S (n+1) m} {a : Tm S (n+1) m}
    (h : Good ρ γ γ (.ext φ ψ X a))
    (b : (i : ULift.{v} {x // M.Contains ψ x}) → Cover (rel (push ρ i.down.val) γ X)) :
    Cover (rel ρ γ (.ext φ ψ X a)) := by
  let J := ULift.{v} {x // M.Contains ψ x}
  refine Cover.ofCodes ((i : J) → (b i).Index)
    (fun f hf i => (b i).name _ (hf.1 _ i.down.property)) ?_
  intro f g u v eq
  refine ⟨?_, u.2⟩
  intro x hx
  let i : J := ⟨⟨x,hx⟩⟩
  have left := (b i).represents _ (u.1 x hx)
  have right := (b i).represents _ (v.1 x hx)
  have e := congrFun eq i
  rw [congrArg (b i).get e] at left
  have p := (h.2.1 x hx).per
  exact p.trans left (p.symm right)

/-- Strong size bound proved structurally for the current grammar. -/
def Good.cover {n m : Nat} {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m}
    (h : Good ρ γ γ A) : Cover (rel ρ γ A) := by
  match A with
  | .unit =>
    refine ⟨ULift.{u} G.carrier, fun i => ground i.down, fun i => ⟨i.down,rfl,rfl⟩, ?_⟩
    rintro _ ⟨x,rfl,_⟩
    exact ⟨⟨x⟩,x,rfl,rfl⟩
  | .path .. =>
    exact Cover.ofCodes PUnit (fun _ _ => .unit) (fun _ _ hx _ _ => hx)
  | .pi A P =>
    let c := cover h.1
    exact piCover h c (fun i => cover (h.2 _ _ (c.valid i)))
  | .sigma A P =>
    let c := cover h.1
    exact sigmaCover h c (fun i => cover (h.2 _ _ (c.valid i)))
  | .ext φ ψ A a =>
    exact extCover h (fun i => cover (h.2.1 _ i.down.property))
termination_by structural A

namespace Cover

variable (c : Cover R) (p : PER R)

def setoid (c : Cover R) (p : PER R) : Setoid c.Index where
  r i j := R (c.get i) (c.get j)
  iseqv := ⟨c.valid, fun e => p.symm e, fun h k => p.trans h k⟩

/-- The quotient of the small cover is at the level of points and
ground elements even though arbitrary observation graphs live higher. -/
abbrev Small (c : Cover R) (p : PER R) : Type (max u v) := Quotient (c.setoid p)

def includeClass : c.Small p → p.Carrier :=
  Quotient.lift (fun i => p.element (c.valid i)) (fun _ _ e => Quotient.sound e)

def shrink (x : p.Carrier) : c.Small p :=
  Quotient.mk (c.setoid p) (c.name _ (rep x).property)

theorem include_shrink (x : p.Carrier) : c.includeClass p (c.shrink p x) = x :=
  Eq.trans (Quotient.sound (p.symm (c.represents _ (rep x).property))) (rep_eq x)

theorem shrink_include (i : c.Small p) : c.shrink p (c.includeClass p i) = i := by
  induction i using Quotient.ind with
  | _ i =>
    let x := p.element (c.valid i)
    have r := p.equal.mp (rep_eq x)
    exact Quotient.sound (p.trans (p.symm (c.represents _ (rep x).property)) r)

end Cover

end
end RSTT.Semantics.Graph
