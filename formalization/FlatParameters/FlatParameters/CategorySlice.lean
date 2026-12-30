import FlatParameters.GluingReading

/-! A map into the actual slice of Cat from two explicit premises. -/

namespace RSTT.FlatParameters.Directed
open TT LICS.Mode
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def sliceOf (p : Expr) :=
  Expr.bind .sigma TT.cat.power (.two .ident (.two .app (.var 0) hi) (p.wk 0))
def lineOf (c d n : Expr) :=
  Expr.bind .lam I (codeAt (c.wk 0) (d.wk 0) (n.wk 0) (.var 0))
def atDiagram (p d n h : Expr) :=
  Expr.pack (sliceOf p) (lineOf (.one .fst p) d n) (codePath p d n h)
def assemble (p n h : Expr) :=
  Expr.bind .lam ((Expr.one .fst p).fn TT.cat)
    (atDiagram (p.wk 0) (.var 0) (n.wk 0) (h.wk 0))

theorem sub_product (s : Sub) (c : Expr) : sub s (product c) = product (sub s c) := by
  simp only [product,sub,sub_fn,constSub s (Categories.categoryTyped .empty)]

theorem sub_familyOn (s : Sub) (c : Expr) : sub s (familyOn c) = familyOn (sub s c) := by
  simp only [familyOn,sub,sub_product,sub_family,sub_wk]; rfl

theorem sub_names (s : Sub) (c : Expr) : sub s (names c) = names (sub s c) := by
  simp only [names,Categories.names,sub_fiber,sub_fn,sub_post,sub_product,sub_familyOn,
    constSub s (Categories.categoryTyped .empty),constSub s (Categories.objectsTyped .empty)]

theorem sub_pointAt (s : Sub) (c d i : Expr) :
    sub s (pointAt c d i) = pointAt (sub s c) (sub s d) (sub s i) := by
  rw [pointAt,sub,sub_product]; rfl

theorem sub_codeAt (s : Sub) (c d n i : Expr) :
    sub s (codeAt c d n i) = codeAt (sub s c) (sub s d) (sub s n) (sub s i) := by
  simp only [codeAt,sub,sub_pointAt]

theorem sub_sliceOf (s : Sub) (p : Expr) :
    sub s (sliceOf p) = sliceOf (sub s p) := by
  simp only [sliceOf,sub,Expr.power,sub_fn,sub_wk,constSub s (Categories.categoryTyped .empty)]
  rfl

theorem lineOfBeta (c d n i : Expr) :
    Conv (.two .app (lineOf c d n) i) (codeAt c d n i) := by
  refine Conv.trans .beta ?_
  rw [← sub_replace,sub_codeAt]
  simp only [sub_replace,Expr.sub_wk]
  exact .refl _

variable {Γ : Env} {c p d n h u v i : Expr}

theorem lineOfTyped (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat))
    (hn : Judges Γ n (names c)) : Judges Γ (lineOf c d n) TT.cat.power := by
  have q := hd.wkFn I
  rw [Expr.constant_wk TT.cat_typed.scope] at q
  have t := hn.wk I
  rw [wk_subst (names _),sub_names,← wk_subst] at t
  rw [Expr.power,Expr.fn,Expr.constant_wk TT.cat_typed.scope]
  exact .lam (.basic .interval) (codeAtTyped (hc.wk _) q t .here)

theorem sliceOfTyped (hp : Judges Γ p TT.cat) : Judges Γ (sliceOf p) (.univ 1) := by
  have t := Judges.here (Γ:=Γ) (a:=TT.cat.power)
  rw [wk_power] at t
  exact .sigma (i:=1) (j:=1) (Categories.categoryTyped Γ).power
    (.ident ((Categories.categoryTyped Γ).wk _) (t.applyFn (.basic .hi)) (hp.wk _))

theorem atDiagramTyped (hp : Judges Γ p TT.cat)
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat))
    (hn : Judges Γ n (names (.one .fst p)))
    (hh : Judges Γ h SubtypeTest.subobject) :
    Judges Γ (atDiagram p d n h) (sliceOf p) := by
  have w := lineOfTyped (.fst hp) hd hn
  refine .pack (sliceOfTyped hp) w ?_
  simp only [Expr.subst,Expr.sub_wk]
  exact (codePathTyped hp hd hn hh).conv
    (.ident (Categories.categoryTyped Γ) (w.applyFn (.basic .hi)) hp)
    (.two (lineOfBeta _ _ _ _).symm (.refl _))

theorem assembleTyped (hp : Judges Γ p TT.cat) (hn : Judges Γ n (names (.one .fst p)))
    (hh : Judges Γ h SubtypeTest.subobject) :
    Judges Γ (assemble p n h) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) := by
  let d := (Expr.one .fst p).fn TT.cat
  have a := hp.wk d
  rw [Expr.constant_wk TT.cat_typed.scope] at a
  have b := Judges.here (Γ:=Γ) (a:=d)
  unfold d at b
  rw [wk_fn,Expr.constant_wk TT.cat_typed.scope] at b
  have k := hn.wk d
  rw [wk_subst (names _),sub_names,← wk_subst] at k
  have t := hh.wk d
  rw [Expr.closed_wk _ 0 (SubtypeTest.subobjectTyped .empty).scope] at t
  have l : (sliceOf p).wk 0 = sliceOf (p.wk 0) := by
    simp only [wk_subst,sub_sliceOf]
  rw [Expr.fn,l]
  exact .lam ((Judges.fst hp).fn (Categories.categoryTyped Γ)) (atDiagramTyped a b k t)

/-- The first input is uniqueness for the specific coherent lift
problem over pairs. The second consists of the four tests for this
particular gluing family over (C → Cat) × I. -/
def fromTests (p u v : Expr) :=
  assemble p (name (.one .fst p) v) (SubtypeTest.uniqueLabels u)

theorem fromTestsTyped (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges Γ v (.one .flat (tests (.one .fst p)))) :
    Judges Γ (fromTests p u v) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  assembleTyped hp.fromLock (nameTyped (.fst hp) hv) (SubtypeTest.subtype hu)

end RSTT.FlatParameters.Directed
