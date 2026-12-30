import OpenReedy.Moves
import OpenReedy.Naturality

/-!
# Reindexing names and values, including applications of declarations
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
variable {M : Mode (@t)}
namespace Move
variable (r : Move M e e' ρ σ g)
include r
theorem add {p : Tope sig n} (hp : Form B.cube p) (d : BaseMap B U ρ)
    (h : ((snd _ _).comp e.pts).comp g = (substitute d).comp ((snd _ _).comp e'.pts)) :
    Move M (e.faceAt p) (e'.faceAt (p.subst ρ)) ρ σ (Naturality.faceMap d h p) :=
  ⟨⟨d.add hp,Naturality.face_points d h hp⟩,fun i => M.face r.wf (hp.subst d.typed) (r.vars i)⟩

end Move
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
private def NameStable (M : Mode (@t)) {n m : Nat} {B : Stage n} {X : Double.{u}}
    (e : Env B m X) (A : Ty sig n m) (T : FamilyAt X) (_ : Named (@t) e A T) :=
  ∀ {k l : Nat} {U : Stage k} {W : Double.{u}} {e' : Env U l W}
    {ρ : PSub sig n k} {σ : TSub sig k m l} {g : Hom W X},
    Move M e e' ρ σ g → Named (@t) e' ((A.ps ρ).sub σ) (T.pull g)

theorem Eval.action {a v} (x : Eval (@t) e a v) (r : Move M e e' ρ σ g) :
    Eval (@t) e' ((a.ps ρ).sub σ) (v.pull g) := by
  induction x using Eval.rec (motive_1 := @NameStable L (@t) M) generalizing k l W with
  | symbol a p _ ih =>
    intro _ _ _ _ _ _ _ _ r
    exact .symbol a (p.comp r.points) fun j => ih j r
  | @path _ _ _ _ _ _ _ _ T a b _ _ _ d s z =>
    intro _ _ _ _ _ _ _ g r
    exact .path (s := a.pull g) (r := b.pull g) (d r) (s r) (z r)
  | pi _ _ d c =>
    intro _ _ _ _ _ _ _ _ r
    rw [← Tagged.Ty.pi_pull]
    exact .pi (d r) (c (r.extend _))
  | sigma _ _ d c =>
    intro _ _ _ _ _ _ _ _ r
    rw [← Tagged.Ty.sigma_pull]
    exact .sigma (d r) (c (r.extend _))
  | ext i _ _ d s =>
    intro _ _ _ _ _ _ _ _ r
    rw [← Tagged.Ty.extension_pull]
    exact .ext i (d (r.over _)) (s (r.over _))
  | var _ j => exact M.read (r.vars j)
  | refl _ q => exact .refl (q r)
  | @elim _ _ _ _ _ A a P d v C s _ _ _ _ u z p y =>
    rw [Tm.ps, Tm.sub, Ty.jType_ps, Ty.jType_sub, Naturality.elim]
    exact .elim (u r) (z r) (p ((r.extend v.type).extend (spoke v))) (y r)
  | lam _ y =>
    rw [Naturality.lam]
    exact .lam (y (r.extend _))
  | app _ _ f z =>
    rw [Naturality.app]
    have k := f r
    rw [Naturality.pi_elem] at k
    exact .app k (z r)
  | pair _ _ y z =>
    erw [Naturality.pair]
    exact .pair (y r) (z r)
  | fst _ y =>
    rw [Naturality.fst]
    have k := y r
    rw [Naturality.sigma_elem] at k
    exact .fst k
  | snd _ y =>
    rw [Naturality.snd]
    have k := y r
    rw [Naturality.sigma_elem] at k
    exact .snd k
  | @extLam _ _ _ _ _ _ _ ψ i T b _ v _ y =>
    rw [Naturality.extLam]
    exact .extLam (e := e') (T := T.pull (over g (geo ψ))) (b := b.pull (over g _)) i
      (v.pull g) (y (r.over _))
  | @eval _ _ _ _ e _ _ _ i T b _ s _ h w _ y =>
    obtain ⟨d,p⟩ := r.points
    erw [Naturality.eval i T b s (point e.pts h w) g, Naturality.point_subst d p h w]
    have k := y r
    rw [Naturality.ext_elem] at k
    exact .eval i (h.subst d.typed) (d.holdsAt w) k
  | void e w T =>
    obtain ⟨d,p⟩ := r.points
    rw [Naturality.void (e := e) (e' := e') (g := g) d w T]
    exact .void _ _ _
  | @glue _ _ _ _ _ _ _ _ _ T b _ _ y z =>
    obtain ⟨d,p⟩ := r.points
    rw [Naturality.glue d p _ b]
    exact .glue (e := e') (T := T.pull g) (Naturality.branchPull d p b)
      (y (r.add (leftForm b.cover) d p)) (z (r.add (rightForm b.cover) d p))
  | _ => first | exact .unit _ | intro _ _ _ _ _ _ _ _ _; exact .unit

theorem Named.action {A T} (x : Named (@t) e A T) (r : Move M e e' ρ σ g) :
    Named (@t) e' ((A.ps ρ).sub σ) (T.pull g) := by
  induction x using Named.rec (motive_2 := fun _ _ _ _ => True) generalizing k l W with
  | symbol a p v _ => exact .symbol a (p.comp r.points) fun j => (v j).action r
  | @path _ _ _ _ _ _ _ _ T a b _ s z d _ _ =>
    exact .path (s := a.pull g) (r := b.pull g) (d r) (s.action r) (z.action r)
  | pi _ _ d c =>
    rw [← Tagged.Ty.pi_pull]
    exact .pi (d r) (c (r.extend _))
  | sigma _ _ d c =>
    rw [← Tagged.Ty.sigma_pull]
    exact .sigma (d r) (c (r.extend _))
  | ext i _ s d _ =>
    rw [← Tagged.Ty.extension_pull]
    exact .ext i (d (r.over _)) (s.action (r.over _))
  | _ => first | exact .unit | trivial

def termMode (t : Table.{u} L) : Mode (@t) where
  rel := Eval (@t)
  read d := d
  var := Eval.var
  shift := by
    intro n m B X e x v w d T
    have r : Move (varMode (@t)) e (e.extend T) Point.var TSub.shift T.projection :=
      ⟨⟨.id w,rfl⟩,fun i => ⟨i.succ,rfl,rfl⟩⟩
    have j := d.action r
    rw [Tm.ps_id,← Tm.shift_eq] at j
    exact j
  point := by
    intro n m B X e x v w d I ψ
    have r : Move (varMode (@t)) e (e.over ψ) PSub.weaken Tm.var (fst _ _) :=
      ⟨⟨.enter w ψ,rfl⟩,fun i => ⟨i,rfl,rfl⟩⟩
    have j := d.action r
    rw [Tm.sub_id] at j
    exact j
  face := by
    intro n m B X e x v p w h d
    have b : BaseMap B (B.add p) Point.var := ⟨.id _,w.cons h,fun _ i => by
      rw [Tope.subst_id]
      exact bySlot (w.cons h) (.there i)⟩
    have r : Move (varMode (@t)) e (e.faceAt p) Point.var Tm.var (inc e.pts p) :=
      ⟨⟨b,rfl⟩,fun i => ⟨i,rfl,rfl⟩⟩
    have j := d.action r
    rw [Tm.ps_id,Tm.sub_id] at j
    exact j

theorem Eval.subst {a v} (x : Eval (@t) e a v) (r : Move (termMode (@t)) e e' ρ σ g) :
    Eval (@t) e' ((a.ps ρ).sub σ) (v.pull g) := x.action r

theorem substitution (t : Table.{u} L) : Substitute (@t) :=
  fun x p v => x.subst ⟨p,v⟩
end
end RSTT.Simplicial.Split.Open
