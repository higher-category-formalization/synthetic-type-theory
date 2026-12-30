import UniverseExtension.Codes

/-! Substitution laws for the coded eliminators. Reindex the *term*
over the equation of codes before applying the corresponding operation.
-/
namespace RSTT.Simplicial.UniverseExtension.Codes
open Transfer Transfer.Double Families Split
universe u
set_option maxHeartbeats 800000
variable {X W : Double.{u+1}} {a : Code X} {b : Code (Extend a)}

theorem lam_congr {c : Code (Extend a)} (x : Term b) (y : Term c)
    (h : b = c) (k : x.map = y.map) : (lam x).map = (lam y).map := by
  cases h
  cases Sec.ext k
  rfl

def pullPi (t : Term (pi b)) (g : Hom W X) :
    Term (pi (a := a.comp g) (b.comp (lift d a g))) :=
  ⟨t.map.comp g,(t.pull g).lies.trans (pi_pull b g).symm⟩

theorem apply_pull (t : Term (pi b)) (g : Hom W X) :
    applyAt (pullPi t g) = (applyAt t).pull (lift d a g) := by
  have e : lam (a := a.comp g) ((applyAt t).pull (lift d a g)) = pullPi t g :=
    Sec.ext ((lam_pull (applyAt t) g).trans
      (congrArg (fun s => s.map.comp g) (pi_eta t)))
  exact (congrArg applyAt e.symm).trans (pi_beta _)

def pullSigma (t : Term (sigma b)) (g : Hom W X) :
    Term (sigma (a := a.comp g) (b.comp (lift d a g))) :=
  ⟨t.map.comp g,(t.pull g).lies.trans (sigma_pull b g).symm⟩

theorem tuple_eq (t : Term (sigma b)) (g : Hom W X) :
    tuple (b := b.comp (lift d a g)) ((first t).pull g) ((second t).pull g) = pullSigma t g :=
  Sec.ext ((tuple_pull (first t) (second t) g).trans
    (congrArg (fun s => s.map.comp g) (sigma_eta t)))

theorem first_pull (t : Term (sigma b)) (g : Hom W X) :
    first (pullSigma t g) = (first t).pull g :=
  (congrArg first (tuple_eq t g).symm).trans (sigma_fst _ _)

theorem second_pull (t : Term (sigma b)) (g : Hom W X) :
    (second (pullSigma t g)).map = (second t).map.comp g :=
  (congrArg (fun s => (second s).map) (tuple_eq t g).symm).trans (sigma_snd _ _)

end RSTT.Simplicial.UniverseExtension.Codes
