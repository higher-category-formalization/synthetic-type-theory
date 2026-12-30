import RezkTransfer.Retract
namespace RSTT.RezkComparison.Fillers
open RSTT.Simplicial RSTT.Simplicial.Segal RSTT.Ordinary Internal
variable {n m l : Nat} {decls : List (Arity sig)} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l} {A D E : Ty sig n m} {x y z f g h a b c : Tm sig n m} {P Q : Ty sig n (m+1)} {σ : TSub sig n m l}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def product (A D : Ty sig n m) := Ty.sigma A (D.sub TSub.shift)
theorem product_sub (A D : Ty sig n m) (σ : TSub sig n m l) :
    (product A D).sub σ = product (A.sub σ) (D.sub σ) := by
  rw [product, Ty.sub, Ty.shift_sub]; rfl

def mk (t : IsType B Γ A) (d : IsType B Γ D) : IsType B Γ (product A D) :=
  .sigmaF t (d.wk t)

def pair (t : HasType B Γ x A) (d : HasType B Γ y D) : HasType B Γ (.pair x y) (product A D) :=
  .pair t.regular.out (d.regular.out.wk t.regular.out) t (by rw [Ty.drop_inst]; exact d)

def snd (z' : HasType B Γ z (product A D)) : HasType B Γ z.snd D := by
  have q := Derivation.snd z'
  rw [Ty.drop_inst] at q
  exact q

def paths (u : Path B Γ A x y) (v : Path B Γ D a b) :
    Path B Γ (product A D) (.pair x a) (.pair y b) := by
  let t := u.typed.regular.out.openPath
  let d := v.typed.regular.out.openPath
  have l := u.onBody (D := product A D) (d := .pair (.var 0) (a.sub TSub.shift)) (by
    rw [product_sub]; exact pair t.1.newest (d.2.1.wk t.1))
  have r := v.onBody (D := product A D) (d := .pair (y.sub TSub.shift) (.var 0)) (by
    rw [product_sub]; exact pair (t.2.2.wk d.1) d.1.newest)
  simp only [Tm.sub, Tm.drop_inst] at l r
  exact l.concat r


variable {p q r : Tm sig n (m+1)} {F : Ty sig n m}

def drop (t : IsType B Γ E) (a : HasType B (Γ.snoc E) p (A.sub TSub.shift))
    (i : HasType B (Γ.snoc A) q (D.sub TSub.shift)) :
    HasType B (Γ.snoc E) (q.sub (TSub.shift.snoc p)) (D.sub TSub.shift) := by
  have j := i.replace ((TypedSubst.shift t.extend).snoc a)
  simp only [Judgment.sub,Ty.sub_comp] at j
  exact j

theorem reduce (p q r : Tm sig n (m+1)) :
    (r.sub (TSub.shift.snoc q)).sub (TSub.shift.snoc p) =
      r.sub (TSub.shift.snoc (q.sub (TSub.shift.snoc p))) := by
  rw [Tm.sub_comp]; congr 1
  funext j
  cases j using Fin.cases <;> rfl

def R.beta (w : R B Γ A D) (t : IsType B Γ E) (a : HasType B (Γ.snoc E) p (A.sub TSub.shift))
    (e : TmEq B (Γ.snoc E) q (w.i.term.sub (TSub.shift.snoc p)) (D.sub TSub.shift)) :
    Path B (Γ.snoc E) (A.sub TSub.shift) (w.r.term.sub (TSub.shift.snoc q)) p := by
  let s := TypedSubst.shift t.extend
  have u := w.law.subst (s.snoc a)
  rw [Ty.sub,Ty.sub_comp, reduce] at u
  have b := w.r.typed.termCongr ((Related.refl s).snoc w.tgt e)
  rw [Ty.sub_comp] at b
  exact u.changeEnds b.sym (.refl a)

def R.prod (w : R B Γ A D) (v : R B Γ E F) : R B Γ (product A E) (product D F) := by
  let t := Fillers.mk w.src v.src
  let u := Fillers.mk w.tgt v.tgt
  have x := t.newest
  have y := u.newest
  rw [product_sub] at x y
  let a := drop t (.fst x) w.i.typed
  let b := drop t (snd x) v.i.typed
  have i := pair a b
  have j := pair (drop u (.fst y) w.r.typed) (drop u (snd y) v.r.typed)
  rw [← product_sub] at i j
  refine ⟨t,u,i.witness,j.witness,?_⟩
  have e := Derivation.fstBeta a.regular.out (b.regular.out.wk a.regular.out) a (b := v.i.term.sub (TSub.shift.snoc (Tm.var 0).snd)) (by
    rw [Ty.drop_inst]; exact b)
  have g := Derivation.sndBetaOf (b.regular.out.wk a.regular.out) a (b := v.i.term.sub (TSub.shift.snoc (Tm.var 0).snd)) (by
    rw [Ty.drop_inst]; exact b)
  rw [Ty.drop_inst] at g
  have l := paths (w.beta t (.fst x) e) (v.beta t (snd x) g)
  rw [← product_sub] at l
  have e' := Derivation.sigmaEta x
  change TmEq _ _ _ _ (product _ _) at e'
  rw [← product_sub] at e'
  simp only [Derivation.witness, Tm.sub, reduce]
  exact l.changeEnds (.refl l.typed.regular.out.openPath.2.1) e'.sym

end RSTT.RezkComparison.Fillers
