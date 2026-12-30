import FlatParameters.LimitPi

/-! Locality of the space of cones from a variable point to a given diagram of points. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def equation (x u y : Script) := piT x fun w => path y (app u w)
def constrained (t x u : Script) := sig t (equation x u)

def withDiagram (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script) :=
  params n d fun a b j t e => d (U n) fun x =>
  d (arr x t) (k a b j t e x)

def relativeType (n : Nat) := withDiagram n piT fun a b j t _ x u =>
  relative a b j t (lam t (equation x u))


def byParam (b x u f : Script) := lam x fun w => lam b fun v => path (app f v) (app u w)
def premise (a b j x u f : Script) :=
  piT x fun w =>
    let g := lam b fun _ => app u w
    eqv (hom b f g) (edge a j f g) (restrict a b j f g)

def specializeType (n : Nat) := withDiagram n piT fun a b j t _ x u =>
  piT (arr b t) fun f => arr (premise a b j x u f)
    (eqv (sections b (lam t (equation x u)) f)
      (sections a (lam t (equation x u)) (along a j f)) (overPre a b j (lam t (equation x u)) f))

def givenType (n : Nat) := withDiagram n piT fun a b j t _ x u =>
  piT (arr b t) fun f =>
    let v := byParam b x u f
    arr (byRow a b j x v) (relativeAt a b j (allRows b x v))

def specialize (n : Nat) := lam (prodType n) fun k =>
  withDiagram n lam fun a b j t _ x u =>
    lam (arr b t) fun f => lift k a b j x (byParam b x u f)
def specInputs (n : Nat) := arr (prodType n) (givenType n)
def specGoal (n : Nat) := arr (prodType n) (specializeType n)
theorem specialized : Every .empty (specialize 0).read (specInputs 0).read :=
  verified (t:=specialize 0) (a:=specInputs 0) 80 (by unfold derivable; decide +kernel)
theorem specSort : Every .empty (specGoal 0).read (.univ 1) :=
  verified (t:=specGoal 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem orthoCongr {x y z w b : Expr} (hx : Conv x y) (hz : Conv z w) :
    Conv (invertible x z (.bind .lam x b)) (invertible y w (.bind .lam y b)) := by
  have hf := convWk (convWk (Conv.bind (o:=.lam) hx (.refl b)))
  have p : Conv (RSTT.FlatParameters.fiber (x.wk 0) ((Expr.bind .lam x b).wk 0) (.var 0))
      (RSTT.FlatParameters.fiber (y.wk 0) ((Expr.bind .lam y b).wk 0) (.var 0)) :=
    .bind (convWk hx) (.two (.two hf (.refl _)) (.refl _))
  exact .bind hz (.bind p (.bind (convWk p) (.refl _)))

def dom : Expr → Expr | .bind _ a _ => a | x => x
def cod : Expr → Expr | .bind _ _ b => b | x => x
def funOf : Expr → Expr | .two _ f _ => f | x => x
def arrows (t : Expr) := funOf (funOf (cod (dom (cod t))))
def trim (t : Expr) := Expr.subst 0 (.basic .star) (Expr.subst 0 (.basic .star) t)
def lhs (t : Expr) := trim (dom (arrows t))
def relation (t : Expr) := cod (trim (arrows t))

theorem byTop {t u : Expr} (h : Conv (lhs t) (lhs u)) (k : Conv (dom t) (dom u))
    (e : t = invertible (lhs t) (dom t) (.bind .lam (lhs t) (relation t)))
    (e' : u = invertible (lhs u) (dom u) (.bind .lam (lhs u) (relation t))) : Conv t u :=
  Eq.mpr (congr (congrArg Conv e) e') (orthoCongr h k)

theorem specBeta : Conv (specInputs 0).read (specGoal 0).read := by
  iterate 9 apply Conv.bind (Conv.refl _)
  apply Conv.bind
  · apply Conv.bind (Conv.refl _)
    refine byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.trans (.two .beta (.refl _)) (.trans .beta (.two (.refl _) (.symm .beta))))
    · exact .bind (.refl _) (.trans .beta (.trans (.two .beta (.refl _))
        (.trans .beta (.two (.symm .beta) (.symm (.trans .beta .beta))))))
  · refine byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.trans .beta (.trans (.bind (.refl _) (.trans
        (.two .beta (.refl _)) .beta)) (.symm .beta)))
    · exact .bind (.refl _) (.trans .beta (.trans .beta (.trans (.bind (.refl _)
        (.trans (.two .beta (.refl _)) .beta)) (.symm (.trans .beta
          (.bind (.refl _) (.two .beta (.refl _))))))))

theorem specTyped : Every .empty (specialize 0).read (specGoal 0).read :=
  specialized.conv specSort specBeta

end Limits
end RSTT.FlatParameters.Derivation
