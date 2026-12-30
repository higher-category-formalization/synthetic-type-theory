import SimplicialModels.Meaning

/-!
# Point substitution, including under the two binders

For each certificate, construct another for the actual simultaneous
substitution. The equation of natural transformations is strict.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

universe u v
variable {n m k : Nat} {B : Base theory n} {U : Base theory k}
  {ρ : PSub sig n k} {I : Cube sig} {D : Shape I} {s t : Point sig n}
  {p q : Tope sig n} {a b : Kind} {G : Profile m}
  {X : Double.{u}} {W : Double.{v}}

def membership (m : BaseMap B U ρ) (h : Holds B (D.atPoint s)) :
    Holds U (D.atPoint (s.subst ρ)) := by
  rw [← Shape.atPoint_subst]
  exact m.holds h

def Guards.sub (e : Guards B D p q s t) (h : BaseMap B U ρ) :
    Guards U D (p.subst ρ) (q.subst ρ) (s.subst ρ) (t.subst ρ) :=
  ⟨h.holds e.cover, e.sortL.subst h.typed,e.sortR.subst h.typed,
    membership (h.add (leftForm e.cover)) e.left,
    membership (h.add (rightForm e.cover)) e.right,
    (h.add (overlapForm e.cover)).holds e.agree⟩

theorem Guards.map_sub (e : Guards B D p q s t) (h : BaseMap B U ρ) :
    (e.sub h).map = e.map.comp (substitute h) := by
  apply Hom.ext
  intro i j z
  apply Subtype.ext
  change ((e.sub h).choose z).val = (e.choose ((substitute h).app z)).val
  have c : (chain i).test ((substitute h).app z).val p ∨
      (chain i).test ((substitute h).app z).val q := trueAt _ e.cover
  rcases c with l | r
  · rw [e.choose_left _ l,(e.sub h).choose_left _ (((chain i).test_subst z.val ρ p).mpr l)]
    exact (chain i).eval_subst _ _ _
  · rw [e.choose_right _ r,(e.sub h).choose_right _ (((chain i).test_subst z.val ρ q).mpr r)]
    exact (chain i).eval_subst _ _ _

def Env.rebase (e : Env X W U G) (h : BaseMap B U ρ) : Env X W B G :=
  ⟨(substitute h).comp e.pt,e.tm⟩

def Env.newest (e : Env X W B G) (a : Kind) : Env X (prod W (a.obj X)) B (more G a) :=
  (e.pull (fst _ _)).snoc a (snd _ _)

theorem Env.fresh_rebase (e : Env X W U G) (h : BaseMap B U ρ) :
    (e.fresh D).rebase (h.over D) = (e.rebase h).fresh D := by
  have j := congrArg (fun f => Hom.comp f (over e.pt (geo D)))
    (substitute_enter (D := D) h)
  exact congrArg (fun g => Env.mk (X := X) (G := G) g (fun i => (e.tm i).comp (fst W (geo D)))) j

noncomputable section
namespace Code

variable {r f : Tm sig n m}

theorem openLam {y : Tm sig n (m+1)} (d : Code B (more G a) y b) (e : Env X W B G) :
    (lam d).run e = curry (d.run (e.newest a)) := by
  change (curry ((d.interpret X).comp (extend X B G a))).comp e.pack = _
  rw [← curry_pre]
  apply congrArg curry
  apply Hom.ext
  intro i j z
  exact congrArg (d.interpret X).app (Prod.ext rfl
    (funext fun k => by cases k using Fin.cases <;> rfl))

theorem runApp (g : Code B G f (.arr a b)) (v : Code B G r a) (e : Env X W B G) :
    (app g v).run e = (uncurry (g.run e)).comp (pair (.id W) (v.run e)) := rfl

theorem runEval (d : Code B G r (.diag D a)) (hs : Typed B.cube s I)
    (v : Holds B (D.atPoint s)) (e : Env X W B G) :
    (eval d hs v).run e = (uncurry (d.run e)).comp (pair (.id W) ((coordinates hs v).comp e.pt)) :=
  rfl

theorem runPaste (d : Code B G r (.diag D a)) (g : Guards B D p q s t) (e : Env X W B G) :
    (paste d g).run e = (uncurry (d.run e)).comp (pair (.id W) (g.map.comp e.pt)) := rfl

theorem rebase (d : Code B G r a) (h : BaseMap B U ρ) :
    ∃ k : Code U G (r.ps ρ) a, ∀ {Y : Double.{u}} {Z : Double.{max u v}} (e : Env Y Z U G),
      k.run e = d.run (e.rebase h) := by
  induction d generalizing k with
  | var j => exact ⟨.var j,fun _ => rfl⟩
  | lam _ ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.lam x,?_⟩
    intro Y Z e
    erw [openLam,openLam,hx]
    rfl
  | app _ _ ih ik =>
    obtain ⟨x,hx⟩ := ih h
    obtain ⟨y,hy⟩ := ik h
    refine ⟨.app x y,?_⟩
    intro Y Z e
    erw [runApp,runApp,hx,hy]
  | @abs _ _ _ _ _ _ D _ _ ih =>
    obtain ⟨x,hx⟩ := ih (h.over D)
    refine ⟨.abs x,?_⟩
    intro Y Z e
    erw [openAbs,openAbs,hx,Env.fresh_rebase]
  | eval _ hs v ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.eval x (hs.subst h.typed) (membership h v),?_⟩
    intro Y Z e
    erw [runEval,runEval,hx,point_substitution h hs v]
    rfl
  | paste _ g ih =>
    obtain ⟨x,hx⟩ := ih h
    refine ⟨.paste x (g.sub h),?_⟩
    intro Y Z e
    erw [runPaste,runPaste,hx,Guards.map_sub]
    rfl

end Code
end
end RSTT.Simplicial.Families
