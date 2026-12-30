import ModalUniverses.Relative

/-!
Detecting the relative counit by vertical lines. A line in a context
has constant image in its lock.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800

namespace World.LineTest
open Lock Rules OpenCodes.Geometry AtPoint
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension
open Inverse Transport
open World.Relative

variable {G : World.{u}} (T : Fam G.lock)
variable {U V W E : Double.{u}}

theorem locked (f : Hom (prod W intervalObject) G.lock.obj) :
    f = (f.comp (pinAt W 0)).comp (fst W intervalObject) := by
  have atFace {m n : ℕ} (z : (prod W intervalObject).level m n) (i : Fin (m+1)) :
      f.app ((prod W intervalObject).pull (.vertex i) (.id n) z) =
        f.app z := by
    have e := f.nat (.vertex i) (.id n) z
    exact e.trans (restrict_id _)
  apply Hom.ext
  intro m n z
  let c : Transfer.Arrow 1 m := ⟨fun _ => 0,fun _ => Fin.le_refl _⟩
  let t : Transfer.Arrow m 1 := z.2
  let e : (prod W intervalObject).level 1 n := (W.pull c (.id n) z.1, Transfer.Arrow.id 1)
  have eq (i : Fin 2) :
      f.app (m:=0) (n:=n) (W.pull (.vertex 0) (.id n) z.1,constAt i) = f.app e := by
    refine Eq.trans ?_ (atFace e i)
    apply congrArg (f.app (m:=0) (n:=n))
    refine Prod.ext ?_ rfl
    exact (W.comp c (.id n) (.vertex i) (.id n) z.1).symm
  exact ((atFace z 0).symm.trans (eq (t 0))).trans
    ((eq 0).symm.trans (atFace (m:=m) (n:=n) (z.1,constAt 0) 0))

variable (p : Hom E W)

/-- Initial data with a constant base line. -/
def input : Hom E (Inputs p) :=
  Sec.extend ((still W).comp p) ⟨.id _, congrArg (fun h => Hom.comp h p) (still_end W 0).symm⟩

abbrev vertical := Sec.context (a29 p) (input p)
abbrev ev := Sec.drop (a29 p) (input p)

/-- The family of constant vertical lines, with its actual initial point. -/
def constant : Hom E (vertical p) := by
  refine Sec.extend (.id E) ⟨still E, Hom.ext ?_⟩
  intro m n z
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact Hom.at (curry_pre p (fst W intervalObject)) z
  · exact Hom.at (still_end E 0) z

theorem vertical_fib (hp : Fib p) : Fib (ev p) :=
  pull_fibration _ _ (RSTT.FlatCriterion.start_fibration hp)

theorem test (hp : Fib p) : Levelwise (constant p) ↔ Triv (ev p) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have eq : map (constant p) ≫ map (ev p) = 𝟙 _ := rfl
  have h := (c.fib _).mpr (vertical_fib p hp)
  unfold Levelwise Triv
  rw [← c.weak,← weakEquivalence_iff,← c.triv, mem_trivialFibrations_iff, and_iff_right h]
  exact ⟨fun e => weakEquivalence_of_precomp_of_fac eq, fun e => weakEquivalence_of_postcomp_of_fac eq⟩

private theorem reads {p : Hom E W} {k : Hom V (Inputs p)} {r : Hom V (Lines E)} :
    (a29 p).comp r = k ↔
    p.comp (uncurry r) = uncurry ((Sec.drop p (atEnd W 0)).comp k) ∧
    (uncurry r).comp (pinAt V 0) = (Sec.var p (atEnd W 0)).map.comp k := by
  constructor
  · intro e; rw [← e]; exact ⟨rfl,rfl⟩
  · rintro ⟨e,h⟩
    have q : (postAt intervalObject p).comp r = (Sec.drop p (atEnd W 0)).comp k :=
      uncurry_inj e
    exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at q z) (Hom.at h z))

private theorem stationary {p : Hom E W} {r : Hom V (Lines E)} {s : Hom V E} :
    (a29 p).comp r = (input p).comp s ↔
    p.comp (uncurry r) = (p.comp s).comp (fst V intervalObject) ∧
    (uncurry r).comp (pinAt V 0) = s := by
  rw [reads]
  have h : uncurry ((still W).comp (p.comp s)) = (p.comp s).comp (fst V intervalObject) :=
    congrArg uncurry (curry_pre (p.comp s) (fst W intervalObject)).symm |>.trans (uncurry_curry _)
  exact iff_of_eq (congrArg (fun w => p.comp (uncurry r) = w ∧
    (uncurry r).comp (pinAt V 0) = s) h)

/-- Keep the coordinate in the displaying object and vary the line in the
context. The lock makes the classifying name constant on either line. -/
private theorem reroute (a : Hom (prod V intervalObject) (family T).total)
    (b : Hom (prod V intervalObject) G.obj)
    (e : ((family T).projection.comp a).comp (pinAt V 0) = b.comp (pinAt V 0)) :
    ∃ a' : Hom (prod V intervalObject) (family T).total,
      (family T).projection.comp a' = b ∧
      (Sec.var T.d.p (family T).name).map.comp a' =
        (Sec.var T.d.p (family T).name).map.comp a ∧
      a'.comp (pinAt V 0) = a.comp (pinAt V 0) := by
  let p := (family T).projection
  let t := Sec.var T.d.p (family T).name
  have h : G.unit.comp (p.comp a) = G.unit.comp b := by
    rw [locked (G:=G) (G.unit.comp (p.comp a)), locked (G:=G) (G.unit.comp b)]
    exact congrArg (fun m => G.unit.comp (m.comp (fst V intervalObject))) e
  have k : T.d.p.comp (t.map.comp a) = (family T).name.comp b :=
    (congrArg (fun m => Hom.comp m a) t.lies).trans (congrArg T.name.comp h)
  exact ⟨Sec.extend b ⟨t.map.comp a,k⟩,rfl,rfl,
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at e.symm z) rfl)⟩

private theorem restores (a b : Hom V (family T).total)
    (e : (family T).projection.comp a = (family T).projection.comp b)
    (h : (Sec.var T.d.p (family T).name).map.comp a =
      (Sec.var T.d.p (family T).name).map.comp b) : a = b :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at e z) (Hom.at h z))

theorem source_of_vertical (h : Triv (ev (family T).projection)) :
    Triv (a29 (family T).projection) := by
  let p := (family T).projection
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms]
  apply fromTests
  intro V W j hj l k m
  let s := (Sec.var p (atEnd G.obj 0)).map.comp k
  let b := uncurry ((Sec.drop p (atEnd G.obj 0)).comp k)
  have e : p.comp (uncurry l) = b.comp (over j intervalObject) := (reads.mp m).1
  have t : (uncurry l).comp (pinAt V 0) = s.comp j := (reads.mp m).2
  have ps : p.comp s = b.comp (pinAt W 0) := Hom.ext fun z => (k.app z).property
  obtain ⟨a,ha,va,sa⟩ := reroute T (uncurry l) ((p.comp (s.comp j)).comp
    (fst V intervalObject)) (congrArg p.comp t)
  have hl : (a29 p).comp (curry a) = (input p).comp (s.comp j) := by
    rw [stationary,uncurry_curry]
    exact ⟨ha,sa.trans t⟩
  obtain ⟨r,hr⟩ := sections_extend h hj s ⟨curry a,hl⟩
  have u : (uncurry r.map).comp (pinAt W 0) = s :=
    (stationary (p:=p) (s:=s) |>.mp r.lies).2
  obtain ⟨d,hd,vd,sd⟩ := reroute T (uncurry r.map) b ((congrArg p.comp u).trans ps)
  refine ⟨curry d,uncurry_inj ?_,reads.mpr ?_⟩
  · rw [uncurry_pre,uncurry_curry]
    refine restores T _ _ ((congrArg (fun w => Hom.comp w (over j intervalObject)) hd).trans e.symm) ?_
    have g : (uncurry r.map).comp (over j intervalObject) = a :=
      (congrArg uncurry hr).trans (uncurry_curry a)
    exact (congrArg (fun w => Hom.comp w (over j intervalObject)) vd).trans
      ((congrArg (Sec.var T.d.p (family T).name).map.comp g).trans va)
  · rw [uncurry_curry]; exact ⟨hd,sd.trans u⟩

/-- The end of a vertical line is fixed over the base. This is the
line object in the slice, presented together with its redundant start. -/
theorem represents (z : Hom V (vertical p)) :
    p.comp (uncurry ((Sec.var (a29 p) (input p)).map.comp z)) =
      (p.comp ((ev p).comp z)).comp (fst V intervalObject) :=
  (stationary (p:=p) (s:=(ev p).comp z) (r:=(Sec.var (a29 p) (input p)).map.comp z) |>.mp
    (congrArg (fun t => Hom.comp t z) (Sec.var (a29 p) (input p)).lies)).1

theorem left_iff : IsReedyLeftFibration (map (family T).projection) ↔
    Levelwise (constant (family T).projection) := by
  have hp := TypeOver.projection_fib (family T)
  rw [← a29_test _ hp, test _ hp]
  exact ⟨fun h => pull_triv _ h, source_of_vertical T⟩

/-- GWB Axiom 6 for arbitrary locked families, in the split semantics. -/
theorem detects :
    Nonempty (criterion (G:=G) T).Value ↔ Levelwise (constant (family T).projection) :=
  (World.Relative.left T).trans (left_iff T)

theorem detects_after {D : World.{u}} (q : Arr D G) :
    Nonempty ((criterion (G:=G) T).pull q).Value ↔
      Levelwise (constant (family (G:=D) (T.pull (freeze (G:=D) (D:=G) q))).projection) := by
  rw [← reindex (D:=D) (G:=G) T q]
  exact detects (G:=D) _

def toLine (z : Hom V (vertical p)) : Hom (prod V intervalObject) E :=
  uncurry ((Sec.var (a29 p) (input p)).map.comp z)

def ofLine (a : Hom V W) (f : Hom (prod V intervalObject) E)
    (e : p.comp f = a.comp (fst V intervalObject)) : Hom V (vertical p) :=
  Sec.extend (f.comp (pinAt V 0)) ⟨curry f, by
    have h : p.comp (f.comp (pinAt V 0)) = a := congrArg (fun t => Hom.comp t (pinAt V 0)) e
    apply (stationary (p:=p) (s:=f.comp (pinAt V 0))).mpr
    rw [uncurry_curry,h]
    exact ⟨e,rfl⟩⟩

theorem to_of (a : Hom V W) (f : Hom (prod V intervalObject) E)
    (e : p.comp f = a.comp (fst V intervalObject)) :
    toLine p (ofLine p a f e) = f := uncurry_curry f

theorem of_to (z : Hom V (vertical p)) :
    ofLine p (p.comp ((ev p).comp z)) (toLine p z) (represents p z) = z := by
  have h := (stationary (p:=p) (s:=(ev p).comp z)
    (r:=(Sec.var (a29 p) (input p)).map.comp z) |>.mp
    (congrArg (fun t => Hom.comp t z) (Sec.var (a29 p) (input p)).lies)).2
  exact Hom.ext fun x => Subtype.ext (Prod.ext (Hom.at h x)
    (Hom.at (curry_uncurry ((Sec.var (a29 p) (input p)).map.comp z)) x))

theorem to_pull (z : Hom V (vertical p)) (j : Hom U V) :
    toLine p (z.comp j) = (toLine p z).comp (over j intervalObject) := rfl

theorem to_constant (s : Hom V E) : toLine p ((constant p).comp s) = s.comp (fst V intervalObject) :=
  congrArg uncurry (curry_pre s (fst E intervalObject)).symm |>.trans (uncurry_curry _)

theorem initial (z : Hom V (vertical p)) :
    (toLine p z).comp (pinAt V 0) = (LineTest.ev p).comp z :=
  (stationary (p:=p) (s:=(LineTest.ev p).comp z)
    (r:=(Sec.var (a29 p) (input p)).map.comp z) |>.mp
    (congrArg (fun v => Hom.comp v z) (Sec.var (a29 p) (input p)).lies)).2

end World.LineTest
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
