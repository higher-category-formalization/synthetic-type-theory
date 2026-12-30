import YonedaComparison.Code

/-!
# Evaluating the typed fragment in a strict display

The object parameter is a global point. An element of the family of
functions out of that point is a section over the whole based arrow
object. Application uses restriction along a classified arrow.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {n m l : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {x y c f u g : Tm sig n m}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}


@[reducible] def Role.meaning (p : Hom E D) (j : Hom Families.one D) : Role → Type (max a e)
  | .object => ULift.{e} (Hom Families.one D)
  | .covariance => Strict p
  | .maps => Sec p (Based.π j)
  | .value => ULift.{a} (Sec p j)
  | .loop => ULift.{e} (Directed.Arrows j j)
  | .component => Directed.Arrows j j → Sec p j
  | .arr s t => s.meaning p j → t.meaning p j

abbrev Environment (p : Hom E D) (j : Hom Families.one D) (G : Profile m) :=
  (i : Fin m) → (G i).meaning p j

def Environment.extend {G : Profile m} {s : Role} (h : Environment p j G)
    (v : s.meaning p j) : Environment p j (push G s) :=
  fun i => Fin.cases (motive := fun k => ((push G s) k).meaning p j) v (fun k => h k) i

def applySection {t : Hom W D} (g : Sec p (Based.π j))
    (r : Directed.Arrows (j.comp (Families.unique W)) t) : Sec p t :=
  let h := Based.ofTerm (a := j) r
  ⟨g.map.comp h.map, (congrArg (fun q => Hom.comp q h.map) g.lies).trans h.lies⟩

def Code.run (p : Hom E D) (j : Hom Families.one D) :
    {m : Nat} → {G : Profile m} → {base : Tm sig n m} → {s : Role} → {t : Tm sig n m} →
    Code G base s t → Environment p j G → s.meaning p j
  | _, _, _, _, _, Code.var i, h => h i
  | _, _, _, _, _, Code.lam b, h => fun v => run p j b (h.extend v)
  | _, _, _, _, _, Code.app f v, h => (run p j f h) (run p j v h)
  | _, _, _, _, _, Code.refl, _ => ⟨(Directed.refl j).term⟩
  | _, _, _, _, _, Code.atBase g, h => fun d => applySection (t := j) (run p j g h) d
  | _, _, _, _, _, Code.atArrow g f, h => ⟨(run p j g h) (run p j f h).down⟩
  | _, _, _, _, _, Code.abstractPair c u d, h =>
    (Local.run (run p j c h) (Based.universal j).term ((run p j u h).down.pull (Families.unique _)) d).down

namespace Code

def ev (G : Profile m) (x : Tm sig n m) :
    Code G x (.arr .maps .value) (Segal.Yoneda.evid x) :=
  .lam (.atArrow (.atBase (.var 0)) .refl)

def send {G : Profile m} (C : Code G x .covariance c) (U : Code G x .value u) :
    Code G x .maps (Segal.Yoneda.send c u) :=
  .abstractPair C U (Local.body _ _ _)

def yon (G : Profile m) (x c : Tm sig n m)
    (C : Code (push G .value) (x.sub TSub.shift) .covariance (c.sub TSub.shift)) :
    Code G x (.arr .value .maps) (Segal.Yoneda.yon c) :=
  .lam (send C (.var 0))

theorem ev_run {G : Profile m} (h : Environment p j G) (g : Sec p (Based.π j)) :
    ((ev G x).run p j h g).down = Families.Covariant.Yoneda.evaluate g := by
  change applySection (t := j) g (Directed.refl j).term = _
  apply Sec.ext
  exact congrArg (fun q : Directed j j => g.map.comp (Based.classify (a := j) q).map)
    (Directed.ofTerm_term (Directed.refl j))

theorem send_run {G : Profile m} (h : Environment p j G)
    (C : Code G x .covariance c) (U : Code G x .value u) :
    (send C U).run p j h = Families.Covariant.Yoneda.extend (run p j C h) (run p j U h).down :=
  Local.ofArrow (c := (c.sub TSub.shift).sub TSub.shift) (f := .var 0)
    (u := (u.sub TSub.shift).sub TSub.shift) (run p j C h) (Based.universal j) ((run p j U h).down.pull (Families.unique _))

theorem send_at {G : Profile m} (h : Environment p j G)
    (C : Code G x .covariance c) (U : Code G x .value u)
    {t : Hom W D} (d : Directed.Arrows (j.comp (Families.unique W)) t) :
    applySection (t := t) ((send C U).run p j h) d =
      (Local.run (run p j C h) d ((run p j U h).down.pull (Families.unique _))
        (Local.body ((c.sub TSub.shift).sub TSub.shift) (.var 0)
          ((u.sub TSub.shift).sub TSub.shift))).down := by
  rw [send_run, Local.computes]
  exact Sec.ext (Families.Covariant.Yoneda.atTerm _ _ d)

end Code
end RSTT.Simplicial.Transfer.YonedaComparison
