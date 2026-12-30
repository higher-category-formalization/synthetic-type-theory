import FlatParameters.FlatPath
import FlatParameters.Relative

/-! Reintroduction at a flat parameter is propositional. Its proof
uses elimination with a flat annotation on the scrutinee. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f g x y z p : Expr} {i j : Nat}

def rebox (z : Expr) :=
  Expr.bind .letFlat z (.one .refl (.one .introFlat (.var 0)))

def reboxMotive := Expr.two .ident (.one .introFlat (.one .out (.var 0))) (.var 0)

theorem reboxTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hz : Judges (Γ.lock flat) z (.one .flat a)) :
    Judges Γ (rebox z) (.two .ident (.one .introFlat (.one .out z)) z) := by
  let d := Expr.one .flat a
  have u : Judges ((Γ.snoc flat d).lock flat) (.var 0) (d.wk 0) :=
    Judges.top (bottom _)
  have m : Judges (Γ.snoc flat d) reboxMotive (.univ i) :=
    .ident ((Judges.flat ha).wk d flat) (.introFlat (.out u)) u.fromLock
  have v : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) :=
    Judges.top (bottom _)
  have w := Judges.introFlat v
  have t : Judges (Γ.snoc flat a) (.one .refl (.one .introFlat (.var 0)))
      (branch reboxMotive) :=
    Judges.conv (.refl w) (.ident (.flat (ha.wkLock a flat)) (.introFlat (.out (.introFlat v.again))) w)
      (.two (.one Conv.extract.symm) (.refl _))
  exact Judges.letFlat (ν:=flat) (bottom _) ha m t hz

theorem reboxBeta (x : Expr) :
    Conv (rebox (.one .introFlat x)) (.one .refl (.one .introFlat x)) := .letFlat

def applyMate (a b f : Expr) := Expr.two .app (underlying a b) (mate a b f)
def liftedBeta (i j : Nat) (a b f : Expr) :=
  let v := inverseTerm (.two .tiny a b) (.one .introFlat f)
  let F := action a b
  concat (max j i) (target a b)
    (.two .app F (.one .introFlat (mate a b f))) (.two .app F v) (.one .introFlat f)
    (.two .ap F (rebox v)) (counitPath (.two .tiny a b) (.one .introFlat f))

def matePath (i j : Nat) (a b f : Expr) := Expr.one .out
  (.two .app (pathMap (max j i) (b.power.fn a) (applyMate a b f) f) (liftedBeta i j a b f))

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (b.power.fn a))
include ha hb hf

theorem applyMateFlat :
    Judges (Γ.lock flat) (applyMate a b f) (b.power.fn a) :=
  (ordinaryAction ha.again hb).applyFn (mateFlat ha hb hf)

theorem liftedBetaTyped :
    Judges Γ (liftedBeta i j a b f) (pathSource (applyMate a b f) f) := by
  have k := Judges.introFlat (mateFlat ha hb hf)
  have v := inverseAt (Judges.tiny ha.again hb.again) (.introFlat hf.again)
  have h := reboxTyped (hb.fn (.reprT ha.again)) v
  have l := actionTyped ha hb
  have r := l.ap k v.fromLock h
  have p := Judges.concat (targetTyped ha hb) (l.applyFn k)
    (l.applyFn v.fromLock) (.introFlat hf) r (betaMate ha hb hf)
  exact p.conv (pathSourceTyped (hb.power.fn ha) (applyMateFlat ha hb hf) hf)
    (.two .mapFlat (.refl _))

/-- The ordinary mate has counit composite equal to f. -/
theorem matePathTyped :
    Judges Γ (matePath i j a b f) (.two .ident (applyMate a b f) f) :=
  unboxPath (hb.power.fn ha) (applyMateFlat ha hb hf) hf (liftedBetaTyped ha hb hf)

end

end RSTT.FlatParameters
