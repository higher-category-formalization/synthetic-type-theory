import Diagrams.Split.Universal

/-! Substitution of the actual arrow of RS 4.6. -/
namespace RSTT.Simplicial.Split.Weak
open Transfer Double Families Families.Extension
universe u
variable {B E W X V U : Double.{u}} {K L J : Double.{0}}
  {p : Hom E B} {i : Hom K L} {j : Hom J L} {a : Hom (prod W L) B}

theorem lambda_change {q : Hom U V} {z : Hom W B} {y : Hom W V}
    {z' : Hom X B} {y' : Hom X V} (g : Hom X W)
    (x : Sec q (y.comp (Sec.drop p z))) (x' : Sec q (y'.comp (Sec.drop p z')))
    (e : z' = z.comp g) (h : y' = y.comp g)
    (f : Hom (Sec.context p z') (Sec.context p z))
    (l : (Sec.drop p z).comp f = g.comp (Sec.drop p z'))
    (r : (Sec.var p z).map.comp f = (Sec.var p z').map)
    (k : x'.map = x.map.comp f) : (lam x').map = (lam x).map.comp g := by
  subst z' y'
  have d : f = lift p z g :=
    Hom.ext fun t => Subtype.ext (Prod.ext (Hom.at l t) (Hom.at r t))
  subst f
  have ex : x' = x.pull (lift p z g) := Sec.ext k
  rw [ex]
  exact lam_natural x g

variable {P : Paths p} {Q : Paths (display i p)}

theorem relative_pull (s : Solution i P Q) (b : Sec p (a.comp (base W i)))
    (r : Sec P.predicate ((Paths.code p a).comp (base W j))) (g : Hom X W)
    (r' : Sec P.predicate ((Paths.code p (a.comp (over g L))).comp (base X j)))
    (hr : r'.map = r.map.comp (over g J)) :
    (relativeFunext s (a := a.comp (over g L)) (b.pull (over g K)) r').map =
      (relativeFunext s b r).map.comp g := by
  have hn : name r' = (name r).comp g := by
    apply Hom.ext; intro m n z
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact Hom.at ((congrArg curry (Paths.code_pull p a (over g L))).trans
        (curry_pre g (Paths.code p a))) z
    · exact Hom.at ((congrArg curry hr).trans (curry_pre _ _)) z
  let q := display j P.predicate
  let d := Sec.drop q (name r)
  let d' := Sec.drop q (name r')
  let f := Sec.extend (g.comp d') (p := q) (a := name r)
    ⟨(Sec.var q (name r')).map,(Sec.var q (name r')).lies.trans
      (congrArg (fun w => Hom.comp w d') hn)⟩
  have hm := (congrArg (Paths.code (display i p)) (Extension.name_pull b g)).trans
    (Paths.code_pull _ _ g)
  unfold relativeFunext
  refine lambda_change g _ _ hn hm f rfl rfl ?_
  apply Hom.ext; intro k l z
  apply congrArg s.map.app
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact Hom.at (Extension.name_pull (i := i) (a := a.comp (over d L))
      (b.pull (over d K)) f) z
  · exact Hom.at (curry_pre f (argument r).map) z

end RSTT.Simplicial.Split.Weak
