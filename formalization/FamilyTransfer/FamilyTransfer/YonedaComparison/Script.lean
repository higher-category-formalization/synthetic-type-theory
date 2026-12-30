import Foundation.RSTT.Simplicial.Yoneda.DirectYoneda
import FamilyTransfer.YonedaComparison.Laws

/-!
# One proof script, two interpretations

The script records a restricted proof fragment. Its two non-computational
steps package transport of an identity and pointwise comparison followed
by extensionality. Both steps have separate proofs on the two sides.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {decls : List (Arity sig)}
variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {x y c f u g : Tm sig n m}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}

namespace Program

abbrev Node (i k : Role) (z : Tm sig n 3) := Code (slots i) (.var 2) k z

def read {i : Role} {z : Tm sig n 3} (d : Node i .maps z) :
    Node i .value (Segal.Yoneda.atId (.var 2) z) :=
  .atArrow (.atBase d) .refl

def write {i : Role} {z : Tm sig n 3} (d : Node i .value z) :
    Node i .maps (Segal.Yoneda.send (.var 1) z) :=
  Code.send (.var 1) d

inductive Script (i : Role) (ext : Bool) : {k : Role} → {l r : Tm sig n 3} →
    Node i k l → Node i k r → Type where
  | evalBeta {z} (d : Node i .maps z) : Script i ext (.app (ev n i) d) (read d)
  | yonBeta {z} (d : Node i .value z) : Script i ext (.app (yon n i) d) (write d)
  | identity {z} (d : Node i .value z) : Script i ext (read (write d)) d
  | componentExt {z} (d : Node i .maps z) : ext = true → Script i ext (write (read d)) d
  | ap {k s f l r} {a : Node i k l} {b : Node i k r} (g : Node i (.arr k s) f) :
      Script i ext a b → Script i ext (.app g a) (.app g b)
  | trans {k l r t} {a : Node i k l} {b : Node i k r} {c : Node i k t} :
      Script i ext a b → Script i ext b c → Script i ext a c

def computeProof (n : Nat) : Script .value false (compute n) (.var 0) :=
  .trans (.ap (ev n _) (.yonBeta (.var 0))) (.trans (.evalBeta _) (.identity _))

def recoverProof (n : Nat) : Script .maps true (recover n) (.var 0) :=
  .trans (.ap (yon n _) (.evalBeta (.var 0))) (.trans (.yonBeta _) (.componentExt _ rfl))

variable {ext : Bool} {i k : Role} {l₁ l₂ : Tm sig n 3} {a : Node i k l₁} {b : Node i k l₂}

noncomputable def source (d : Node i k l₁) (C : Segal.Covariant B Γ A P)
    (X : HasType B Γ x A) (V : HasType B Γ u (i.ty A x P)) :
    HasType B Γ (l₁.sub (params x C.proof.term u)) (k.ty A x P) :=
  d.typed (σ := params x C.proof.term u) C.family X (assigned C X i V)

/-- Build an actual path of the internal language. -/
noncomputable def Script.internal (e : Script i ext a b) (C : Segal.Covariant B Γ A P)
    (X : HasType B Γ x A) (V : HasType B Γ u (i.ty A x P))
    (assumptions : ext = true → WeakFunext B Γ) :
    Path B Γ (k.ty A x P) (l₁.sub (params x C.proof.term u)) (l₂.sub (params x C.proof.term u)) := by
  induction e with
  | evalBeta d =>
    rw [Tm.sub, Segal.Yoneda.evid_sub, Segal.Yoneda.atId_sub]
    exact (Segal.Yoneda.evalBeta C.family X (source d C X V)).toPath
  | yonBeta d =>
    rw [Tm.sub, Segal.Yoneda.yon_sub, Segal.Yoneda.send_sub]
    exact (Segal.Yoneda.yonBeta C X (source d C X V)).toPath
  | identity d =>
    rw [Segal.Yoneda.atId_sub, Segal.Yoneda.send_sub]
    let t := source d C X V
    exact (Segal.Yoneda.sendAt C X t (idEdge X)).toPath.concat (C.unit X t)
  | componentExt d t =>
    let w := assumptions t
    rw [Segal.Yoneda.send_sub, Segal.Yoneda.atId_sub]
    exact Segal.Yoneda.Direct.recoverSend C X (source d C X V) w
  | ap d _ ih => exact ih.ap (source d C X V)
  | trans _ _ ih jh => exact ih.concat jh

/-- Validate each rule independently at a strict display. -/
theorem Script.strict (e : Script i ext a b) (S : Strict p) (v : i.meaning p j) :
    a.run p j (args j S i v) = b.run p j (args j S i v) := by
  let h := args j S i v
  induction e with
  | evalBeta _ => rfl
  | yonBeta _ => rfl
  | identity d =>
    let y := (d.run p j h).down
    have z := Code.send_run h (.var 1) d
    exact congrArg ULift.up ((congrArg
      (fun g : Sec p (Based.π j) => applySection (t := j) g (Directed.refl j).term)
        z).trans (identityAt S y))
  | componentExt d _ =>
    let g := d.run p j h
    apply section_ext
    intro t r
    have z := Code.send_at h (.var 1) (read d) r
    rw [Local.computes] at z
    exact z.trans (componentPath n S g r)
  | ap d _ ih => exact congrArg (d.run p j h) ih
  | trans _ _ ih jh => exact ih.trans jh

theorem compute_run (n : Nat) (S : Strict p) (a : Sec p j) :
    ((compute n).run p j (args j S .value (ULift.up a))).down = a :=
  congrArg ULift.down ((computeProof n).strict S (j := j) (ULift.up a))

theorem recover_run (n : Nat) (S : Strict p) (h : Sec p (Based.π j)) :
    (recover n).run p j (args j S .maps h) = h :=
  (recoverProof n).strict S (j := j) h

noncomputable def computePath (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)
    (V : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt P x) ((Segal.Yoneda.evid x).app ((Segal.Yoneda.yon C.proof.term).app u)) u := by
  have e := (computeProof n).internal C X V (fun h => by cases h)
  simp only [Tm.sub, Segal.Yoneda.evid_sub, Segal.Yoneda.yon_sub] at e
  exact e

noncomputable def recoverPath (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)
    (M : HasType B Γ g (Segal.Yoneda.maps A x P)) (w : WeakFunext B Γ) :
    Path B Γ (Segal.Yoneda.maps A x P)
      ((Segal.Yoneda.yon C.proof.term).app ((Segal.Yoneda.evid x).app g)) g := by
  have e := (recoverProof n).internal C X M (fun _ => w)
  simp only [Tm.sub, Segal.Yoneda.evid_sub, Segal.Yoneda.yon_sub] at e
  exact e

/-- Assemble the paths interpreted from the scripts into the internal theorem.
Both inputs remain free ordinary variables in the two applications of funext. -/
noncomputable def internalInverse (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)
    (w : WeakFunext B Γ) :
    Ordinary.Inverse B Γ (Segal.Yoneda.maps A x P) (fiberAt P x)
      (Segal.Yoneda.evid x) (Segal.Yoneda.yon C.proof.term) := by
  let i := Segal.Yoneda.form C.family X
  let j := C.family.instantiate X.regular.ctx X
  have g := i.newest
  have u := j.newest
  rw [Segal.Yoneda.maps_sub] at g
  rw [Ty.inst_sub] at u
  apply Functions.inverse w (Segal.Yoneda.evaluation C.family X) (Segal.Yoneda.yonTyped C X)
  · rw [Tm.expand, Segal.Yoneda.yon_sub, Segal.Yoneda.evid_sub, Segal.Yoneda.maps_sub]
    exact recoverPath (C.wk i) (X.wk i) g (w.wk i)
  · rw [Tm.expand, Segal.Yoneda.yon_sub, Segal.Yoneda.evid_sub, fiberAt, Ty.inst_sub]
    exact computePath (C.wk j) (X.wk j) u

noncomputable def internalEquiv (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)
    (w : WeakFunext B Γ) :
    Witness B Γ ((Segal.Yoneda.maps A x P).isEquiv (fiberAt P x) (Segal.Yoneda.evid x)) :=
  (internalInverse C X w).equiv

end Program
end RSTT.Simplicial.Transfer.YonedaComparison
