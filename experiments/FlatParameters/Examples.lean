import FlatParameters.Closed
import FlatParameters.Relative
import FlatParameters.Access

/-! Open A8 at two universe variables and a variable of map type. -/
namespace RSTT.FlatParameters.Tests
open TT LICS.Mode

def params (i j : Nat) :=
  (Env.empty.snoc flat (.univ i)).snoc flat (.univ j)

def maps (i j : Nat) :=
  (params i j).snoc flat ((Expr.var 0).power.fn (.var 1))

variable (i j : Nat)

theorem typesValid : Valid (params i j) :=
  .snoc (.snoc .empty (.typeU _)) (.typeU _)

theorem A : Judges ((params i j).lock flat) (.var 1) (.univ i) :=
  .var ⟨rfl,⟨Nat.lt_succ_self 1,bottom flat⟩⟩

theorem B : Judges ((params i j).lock flat) (.var 0) (.univ j) :=
  Judges.top (bottom _)

example : Valid (maps i j) :=
  .snoc (typesValid i j) ((B i j).power.fn (A i j))

example : Judges (params i j) (.one .eps (.var 1))
    ((Expr.one .repr (.var 1)).power.fn (.var 1)) :=
  .eps (A i j)

example : Judges (params i j) (axiom8 (.var 1) (.var 0)) (.univ (max j i)) :=
  axiom8Typed (A i j) (B i j)

example : Judges (params i j) (.two .tiny (.var 1) (.var 0)) (axiom8 (.var 1) (.var 0)) :=
  .tiny (A i j) (B i j)

example : Judges (params i j) (backwards (target (.var 1) (.var 0)) (.two .tiny (.var 1) (.var 0)))
    ((target (.var 1) (.var 0)).fn (source (.var 1) (.var 0))) :=
  inverseTyped (A i j) (B i j)

example : Judges (maps i j) (mate (.var 2) (.var 1) (.var 0))
    ((Expr.var 1).fn (.one .repr (.var 2))) :=
  mateTyped ((A i j).wkLock _ flat) ((B i j).wkLock _ flat)
    (Judges.top (bottom _))

/-- Keep the two flat types available inside an ordinary lambda. -/
example : Judges (params i j)
    (.bind .lam (target (.var 1) (.var 0)) (counitPath (.two .tiny (.var 2) (.var 1)) (.var 0)))
    (.bind .pi (target (.var 1) (.var 0)) (.two .ident
      (.two .app (action (.var 2) (.var 1)) (inverseTerm (.two .tiny (.var 2) (.var 1)) (.var 0)))
      (.var 0))) := by
  let R := target (.var 1) (.var 0)
  exact .lam (targetTyped (A i j) (B i j))
    (rightTriangle ((A i j).wkLock R) ((B i j).wkLock R) (Judges.here (a:=R)))

/-- Instantiate the flat parameter by a term with the required locked typing. -/
example {Γ : Env} {t : Expr} (h : Judges (Γ.lock flat) t (.univ i)) :
    Judges Γ (.one .repr t) (.univ i) := by
  have k : Judges (Γ.snoc flat (.univ i)) (.one .repr (.var 0)) (.univ i) :=
    .reprT (Judges.top (bottom _))
  exact k.inst h

example {z : Expr} : ¬ Judges ((params i j).bind (.univ 0))
    (.one .repr (Expr.var 0).power) z :=
  blocked .repr (.inr rfl)

example {z : Expr} : ¬ Judges ((params i j).bind (.univ 0))
    (.two .tiny (.var 2) (.var 0)) z :=
  blocked .second rfl

example {z : Expr} : ¬ Judges (((params i j).bind (.univ 0)).bind (.univ 0))
    (.one .eps (.var 1)) z :=
  unavailable (fun h => (by decide : ¬ Cell plain flat) (Env.use_zero.mp (Env.use_succ.mp h)))
    .eps rfl

example {g t a} (d : TT.Has g t a) : Judges (ordinary g) t a := preserve d

/-- A:♭Uᵢ and a genuine flat parameter P:Aᴵ → Uⱼ.
The output classifier is formed at a fresh ordinary a:A. -/
def tests (i j : Nat) :=
  (Env.empty.snoc flat (.univ i)).snoc flat ((Expr.var 0).power.fn (.univ j))

example : Valid (tests i j) :=
  .snoc (.snoc .empty (.typeU _))
    ((Judges.top (Γ:=Env.empty) (a:=.univ i) (bottom flat)).power.fn (.typeU _))

example : Judges ((tests i j).bind (.var 1))
    (transpose (.var 1) (.two .app (.var 1) (.var 0))) (.univ (max i j)) := by
  have a : Judges ((tests i j).lock flat) (.var 1) (.univ i) :=
    .var ⟨rfl,⟨Nat.lt_succ_self 1,bottom flat⟩⟩
  have p : Judges ((tests i j).lock flat) (.var 0) ((Expr.var 1).power.fn (.univ j)) :=
    Judges.top (bottom flat)
  exact transposeTyped a ((p.wkFn (Expr.var 1).power).applyFn Judges.here)

example (x p y : Expr) :
    Expr.subst 0 y (transpose x p) = transposeAt x p y := transpose_inst _ _ _

end RSTT.FlatParameters.Tests
