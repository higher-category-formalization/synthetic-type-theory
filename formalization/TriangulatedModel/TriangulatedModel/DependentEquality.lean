import TriangulatedModel.ModalEquality

/-!
# Dependent pairs and based induction in the elaboration graph

The two-variable context, the double substitution and the motive are
those of LICSModes. Both sides of each computation have a common
interpretation. The second projection also uses typed conversion
along the first projection computation.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
attribute [local instance] kanQuillenModelCategory

namespace Scope
variable {n : Nat} {Γ : Ctx n} {X : Cubes.{u}} {G : Scope Γ X}
    {a x y z : Expr n} {A : Family X} {t : A.Value}

theorem Elab.plainSingle (e : Elab (.tm G x a A t)) :
    Elab (.sub G (G.snoc .plain a A) (LICS.single x) (A.graph t)) := by
  apply Elab.single (μ := .plain) (t := t)
  rw [plain_lock]
  exact e

section
variable {c : Expr (n+1)} {C : Family A.total} {b : (C.pull (A.graph t)).Value}
    (u : Elab (.ty G a A)) (v : Elab (.ty (G.snoc .plain a A) c C))
    (e : Elab (.tm G x a A t)) (d : Elab (.tm G y (c.sub (LICS.single x)) (C.pull (A.graph t)) b))

include u v e d in
theorem Elab.fstBeta :
    Computes G (.fst (.pair x y)) x a ⟨A.d,t.val⟩ := by
  refine ⟨.fstBeta u.forget v.forget e.forget d.forget,?_,(reads_iff t).mpr e⟩
  have r := (u.pack v e d).fst
  rw [Family.first_beta] at r
  exact (reads_iff t).mpr r

include u v e d in
theorem Elab.sndBeta :
    Computes G (.snd (.pair x y)) y (c.sub (LICS.single x)) ⟨C.d,b.val⟩ := by
  refine ⟨.sndBeta u.forget v.forget e.forget d.forget,?_,(reads_iff b).mpr d⟩
  have m := Elab.subTy e.plainSingle v
  have k : Elab (.ty G (c.sub (LICS.single x)) (C.pull (A.graph (A.first C (A.pack C t b))))) := by
    rw [Family.first_beta]
    exact m
  have h := (u.pack v e d).snd.conv k
    (Derives.tyCong (μ := .plain) (u.fstBeta v e d).eq v.forget)
  have r := (reads_iff (A.second C (A.pack C t b))).mpr h
  rw [Family.second_beta] at r
  exact r

include u v in
theorem Elab.pairEta {s : (A.sigma C).Value} (w : Elab (.tm G z (.sigma a c) (A.sigma C) s)) :
    Computes G (.pair (.fst z) (.snd z)) z (.sigma a c) ⟨(A.sigma C).d,s.val⟩ := by
  refine ⟨.pairEta w.forget,?_,(reads_iff s).mpr w⟩
  have r := u.pack v w.fst w.snd
  rw [Family.sum_eta] at r
  exact (reads_iff s).mpr r
end

variable {v : A.Value} {p : (A.identity t v).Value}

theorem Elab.proofTy (u : Elab (.ty G a A)) (e : Elab (.tm G x a A t)) :
    Elab (.ty (G.snoc .plain a A) (Ctx.second a x) (A.dependent t)) := by
  let k := Elab.proj G .plain a A
  have l := Elab.last G .plain a A
  rw [plain_lock] at l
  have j := Elab.subTy k u
  have q := Elab.subTm k e
  rw [wk,Expr.var_ren] at j
  rw [wk,Expr.var_ren,Expr.var_ren] at q
  exact Elab.path j q l

theorem Elab.paths (h : Elab (.ctx G)) (u : Elab (.ty G a A)) (e : Elab (.tm G x a A t)) :
    Elab (.ctx (G.paths a x A t)) := by
  have k : Elab (.ctx (G.snoc .plain a A)) :=
    Elab.extend h (by rw [plain_lock]; exact u)
  exact Elab.extend k (μ := .plain) (a := Ctx.second a x) (A := A.dependent t)
    (by rw [plain_lock]; exact u.proofTy e)

theorem Elab.double (h : Elab (.tm G y a A v))
    (r : Elab (.tm G z (.path a x y) (A.identity t v) p)) :
    Elab (.sub G (G.paths a x A t) (LICS.double y z) (A.double t v p)) := by
  apply Elab.pair (μ := .plain) (a := Ctx.second a x) (A := A.dependent t)
    (t := A.proofValue t v p) h.plainSingle
  apply (reads_iff _).mp
  rw [plain_lock]
  simp only [Ctx.second,Expr.sub,Expr.drop_single]
  exact (reads_iff p).mpr r

theorem Elab.indBeta {m : Expr (n+2)} {M : Family (A.dependent t).total}
    {d : (M.pull (A.atRefl t)).Value} (u : Elab (.ty G a A)) (e : Elab (.tm G x a A t))
    (k : Elab (.ty (G.paths a x A t) m M))
    (r : Elab (.tm G z (m.sub (LICS.double x (.refl x))) (M.pull (A.atRefl t)) d)) :
    Computes G (.ind m z x (.refl x)) z (m.sub (LICS.double x (.refl x))) ⟨M.d,d.val⟩ := by
  refine ⟨.indBeta u.forget e.forget k.forget r.forget,?_,(reads_iff d).mpr r⟩
  have q := u.ind e k r e (u.refl e)
  rw [Family.ind_beta] at q
  exact (reads_iff d).mpr q

end Scope
end RSTT.Triangulated.Context
