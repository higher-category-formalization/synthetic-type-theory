import ModalFin.Permutation
import ModalFin.Mapping

/-! The flat object space of the skeleton, in every degree. -/

namespace ModalFin.Symmetry

open Stage

variable {n m k : Nat}

/-- The usual nerve of the one-object category of permutations, written
with all forward edges and the equations for composable pairs. -/
structure B (n m : Nat) where
  edge : (r s : V m) → r ≤ s → Perm n
  unit : ∀ r, edge r r (Fin.le_refl _) = Iso.refl _
  mul : ∀ r s t h k, (edge r s h).thenIso (edge s t k) = edge r t (Fin.le_trans h k)

namespace B

variable {j : Nat}

theorem ext {D F : B n m} (h : ∀ r s p, D.edge r s p = F.edge r s p) : D = F := by
  have e := funext fun r => funext fun s => funext fun p => h r s p
  cases D
  cases F
  cases e
  rfl

def pull (D : B n m) (a : Ord k m) : B n k where
  edge r s h := D.edge (a.atV r) (a.atV s) (a.mono h)
  unit _ := D.unit _
  mul _ _ _ _ _ := D.mul _ _ _ _ _

/-- The normalized frame uses the arrow from the initial vertex. -/
def frame (D : B n m) (r : V m) := D.edge 0 r (Fin.zero_le r)

/-- Extend to both directions by inverting the frame. -/
def path (D : B n m) (r s : V m) : Perm n := (D.frame r).symm.thenIso (D.frame s)

theorem path_id (D : B n m) (r : V m) : D.path r r = Iso.refl _ :=
  rev_cancel _

theorem path_mul (D : B n m) (r s t : V m) :
    (D.path r s).thenIso (D.path s t) = D.path r t := by
  apply perm_ext
  intro a
  change (D.frame t).toFun ((D.frame s).invFun ((D.frame s).toFun _)) =
    (D.frame t).toFun _
  rw [(D.frame s).left]

theorem path_ordered (D : B n m) (r s : V m) (h : r ≤ s) :
    D.path r s = D.edge r s h := by
  apply perm_ext
  intro a
  have e : (D.frame r).thenIso (D.edge r s h) = D.frame s :=
    D.mul 0 r s (Fin.zero_le _) h
  change (D.frame s).toFun ((D.frame r).invFun _) = _
  rw [← e]
  change (D.edge r s h).toFun ((D.frame r).toFun ((D.frame r).invFun a)) = _
  rw [(D.frame r).right]

theorem path_pull (D : B n m) (a : Ord k m) (r s : V k) :
    (D.pull a).path r s = D.path (a.atV r) (a.atV s) := by
  have e (i : V k) : (D.pull a).frame i = D.path (a.atV 0) (a.atV i) :=
    (D.path_ordered _ _ (a.mono (Fin.zero_le i))).symm
  unfold path
  rw [e, e]
  exact D.path_mul _ _ _

def grid (D : B n m) : skeleton.Grid ⟨0,m⟩ where
  obj _ := n
  map a b _ := extend (D.path a.2 b.2)
  unit a := by rw [path_id, extend_id]
  mul a b c p q := by rw [← extend_mul, path_mul]

theorem grid_edge (D : B n m) (r s : V m) (h : r ≤ s) :
    D.grid.map (0,r) (0,s) (Fin.le_refl _) = extend (D.edge r s h) :=
  congrArg extend (D.path_ordered r s h)

theorem grid_pull (D : B n m) (a : Ord k m) :
    D.grid.pull (Arr.mk (.id 0) a) = (D.pull a).grid := by
  apply Cat.Grid.ext
  · intro r
    rfl
  · intro r s h
    exact heq_of_eq (congrArg extend (D.path_pull a r.2 s.2)).symm

theorem grid_injective {D F : B n m} (e : D.grid = F.grid) : D = F := by
  apply B.ext
  intro r s h
  apply extend_injective
  exact (D.grid_edge r s h).symm.trans ((eq_of_heq
    (Cat.Grid.compare_map e (0,r) (0,s) (Fin.le_refl _))).trans (F.grid_edge r s h))

end B

abbrev FlatCell (m : Nat) := skeleton.Grid ⟨0,m⟩

theorem arity (D : FlatCell m) (a : Index ⟨0,m⟩) : D.obj a = D.obj (0,0) := by
  rcases a with ⟨r, s⟩
  have h : r = 0 := by apply Fin.ext; change r.val = 0; have hr : r.val < 1 := r.isLt; omega
  subst r
  exact same_arity (D.vertical 0 s 0)

/-- All arities, with their full vertical nerves. -/
abbrev Union (m : Nat) := Σ n, B n m

def grid (d : Union m) : FlatCell m := d.2.grid

theorem grid_injective {d e : Union m} (h : grid d = grid e) : d = e := by
  rcases d with ⟨n, D⟩
  rcases e with ⟨k, F⟩
  have a : n = k := congrArg (fun t => t.obj (0,0)) h
  subst k
  exact congrArg (Sigma.mk n) (B.grid_injective h)

/-- A flat cell has a single arity. After changing its object function
along this equality, every vertical edge is a based automorphism. -/
private def normalize {o : Index ⟨0,m⟩ → skeleton.Obj} {n : Nat} (e : o = fun _ => n)
    (f : ∀ a b, a.1 ≤ b.1 → skeleton.Hom (o a) (o b))
    (unit : ∀ a, f a a (Fin.le_refl _) = skeleton.one (o a))
    (mul : ∀ a b c p q, skeleton.seq (f a b p) (f b c q) = f a c (Fin.le_trans p q)) :
    {D : B n m // D.grid = ⟨o, f, unit, mul⟩} := by
  subst o
  let arrow (i j : V m) := f (0,i) (0,j) (Fin.le_refl _)
  have one (i : V m) : arrow i i = skeleton.one n := unit _
  have comp (i j k : V m) : skeleton.seq (arrow i j) (arrow j k) = arrow i k :=
    mul _ _ _ _ _
  let aut (i j : V m) : Aut n :=
    ⟨arrow i j, arrow j i, (comp i j i).trans (one i), (comp j i j).trans (one j)⟩
  have back (i j : V m) : extend (aut i j).perm = arrow i j := extend_perm (aut i j)
  let D : B n m :=
    { edge := fun i j _ => (aut i j).perm
      unit := fun i => extend_injective ((back i i).trans ((one i).trans (extend_id n).symm))
      mul := fun i j k _ _ => extend_injective (by
        change extend ((aut i j).perm.thenIso (aut j k).perm) = extend (aut i k).perm
        rw [extend_mul, back, back, back, comp]) }
  have visible (i : V m) : extend (D.frame i) = arrow 0 i := back 0 i
  have paths (i j : V m) : extend (D.path i j) = arrow i j := by
    change extend ((D.frame i).symm.thenIso (D.frame j)) = _
    rw [extend_mul, visible, ← comp 0 i j, ← visible, ← skeleton.assoc,
      ← extend_mul, rev_cancel, extend_id, skeleton.left]
  refine ⟨D, Cat.Grid.ext (fun _ => rfl) ?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have u (r : V 0) : r = 0 := by apply Fin.ext; change r.val = 0; have hr := r.isLt; omega
  cases u a
  cases u b
  exact heq_of_eq (paths i j)

def read (D : FlatCell m) : Union m :=
  ⟨D.obj (0,0), (normalize (funext (arity D)) D.map D.unit D.mul).val⟩

theorem grid_read (D : FlatCell m) : grid (read D) = D :=
  (normalize (funext (arity D)) D.map D.unit D.mul).property

theorem read_grid (d : Union m) : read (grid d) = d :=
  grid_injective (grid_read _)

/-- In every vertical degree, the flat object space of the skeleton is
the disjoint union of the nerves of the symmetric groups. -/
def comparison (m : Nat) : Iso (Union m) (FlatCell m) :=
  ⟨grid, read, read_grid, grid_read⟩

abbrev classifying : Ctx.{0} where
  cell i := Union i.v
  res a d := ⟨d.1, d.2.pull a.v⟩
  id_res _ := rfl
  comp_res _ _ _ := rfl

def realize : Ctx.Sub classifying skeleton.nerve.flat where
  app _ := grid
  natural a d := d.2.grid_pull a.v

def extract : Ctx.Sub skeleton.nerve.flat classifying where
  app _ := read
  natural a D := by
    apply grid_injective
    exact ((read D).2.grid_pull a.v).symm.trans
      ((congrArg (fun t : FlatCell _ => t.pull a.zero) (grid_read D)).trans (grid_read _).symm)

theorem realize_extract : realize.thenSub extract = Ctx.identity classifying :=
  Ctx.Sub.ext fun _ => read_grid

theorem extract_realize : extract.thenSub realize = Ctx.identity skeleton.nerve.flat :=
  Ctx.Sub.ext fun _ => grid_read

/-- A frame specifies a simplex including all faces. -/
def frames (f : V m → Perm n) : B n m where
  edge r s _ := (f r).symm.thenIso (f s)
  unit _ := rev_cancel _
  mul r s t _ _ := by
    apply perm_ext
    intro i
    change (f t).toFun ((f s).invFun ((f s).toFun _)) = _
    rw [(f s).left]
    rfl

def loop (s : Perm n) : B n 1 :=
  frames fun i => if i = 0 then Iso.refl _ else s

theorem loop_edge (s : Perm n) : (loop s).edge 0 1 (by decide) = s := by
  apply perm_ext
  intro i
  rfl

theorem loop_action (s : Perm n) (i : Fin n) :
    ((loop s).grid.map (0,0) (0,1) (Fin.le_refl _)).val i.succ = (s.toFun i).succ := by
  rw [B.grid_edge _ _ _ (by decide), loop_edge, extend_at]

theorem loop_injective {s t : Perm n} (e : (loop s).grid = (loop t).grid) : s = t := by
  have h := B.grid_injective e
  rw [← loop_edge s, h, loop_edge]

/-- The full finite pointed diagram retains the based map itself. -/
def intoAll : Ctx.Sub skeleton.nerve decode.{0}.finStar.nerve where
  app _ D := ⟨fun a => shape (D.obj a), D.map, D.unit, D.mul⟩
  natural _ _ := rfl

abbrev view (D : B n m) : decode.{0}.finStar.Grid ⟨0,m⟩ :=
  intoAll.flatMap.app ⟨0,m⟩ D.grid

/-- Recover the concrete action even in the full diagram where the
type of a cell can change along a vertical arrow. -/
theorem view_action (D : B n m) (r s : V m) (i : Fin n) :
    ((view D).map (0,r) (0,s) (Fin.le_refl _)).val i.succ = ((D.path r s).toFun i).succ :=
  extend_at _ _

theorem loop_nondegenerate (s : Perm n) (hne : s ≠ Iso.refl _)
    (D : decode.{0}.finStar.Grid ⟨0,0⟩) :
    view (loop s) ≠ D.pull (Arr.mk (i := ⟨0,1⟩) (.id 0) (.const 0)) := by
  have deg : ∀ G : decode.{0}.finStar.Grid ⟨0,1⟩,
      G = D.pull (Arr.mk (.id 0) (.const 0)) →
      ∀ x : decode.fiber (G.obj (0,0)), ∀ e : G.obj (0,0) = G.obj (0,1),
        (G.map (0,0) (0,1) (Fin.le_refl _)).val x = cast (congrArg decode.fiber e) x := by
    rintro _ rfl x e
    change (D.map (0,0) (0,0) _).val x = _
    rw [D.unit]
    rfl
  intro e
  apply hne
  apply perm_ext
  intro i
  exact Fin.succ_inj.mp ((loop_action s i).symm.trans (deg _ e i.succ rfl))

def fold : skeleton.Grid ⟨1,0⟩ :=
  Cat.Grid.edge (C := skeleton) 2 1 Examples.fold

theorem fold_in_full : intoAll.app ⟨1,0⟩ fold =
    decode.readGrid.app _ ⟨Examples.foldGrid, Examples.fold_allowed⟩ := by
  apply Cat.Grid.ext
  · rintro ⟨i,j⟩
    change Fin 2 at i
    match i with | 0 => rfl | 1 => rfl
  · rintro ⟨i,r⟩ ⟨j,s⟩ h
    change Fin 2 at i j
    match i, j with
    | 0, 0 | 0, 1 | 1, 1 => rfl
    | 1, 0 => exact False.elim ((show ¬ (1 : Fin 2) ≤ 0 by decide) h)

/-- Distinct arities cannot be joined by a vertical simplex. -/
theorem no_vertical_fold (D : FlatCell m) (r s : V m)
    (a : D.obj (0,r) = 2) (b : D.obj (0,s) = 1) : False :=
  (by decide : (2 : Nat) ≠ 1) (a.symm.trans ((same_arity (D.vertical 0 r s)).trans b))

/-- The horizontal fold is admitted by the finite-object cut, and it is
outside the image of the flat counit. -/
theorem fold_not_flat (D : skeleton.nerve.flat.cell ⟨1,0⟩) :
    skeleton.nerve.eps.app ⟨1,0⟩ D ≠ fold := by
  intro e
  exact no_vertical_fold D 0 0 (congrArg (fun G => G.obj (0,0)) e)
    (congrArg (fun G => G.obj (1,0)) e)

theorem loop_mul (s t : Perm n) : skeleton.seq
    ((loop s).grid.map (0,0) (0,1) (Fin.le_refl _))
    ((loop t).grid.map (0,0) (0,1) (Fin.le_refl _)) =
    (loop (s.thenIso t)).grid.map (0,0) (0,1) (Fin.le_refl _) := by
  rw [B.grid_edge _ _ _ (by decide), B.grid_edge _ _ _ (by decide),
    B.grid_edge _ _ _ (by decide), loop_edge, loop_edge, loop_edge, extend_mul]
  rfl

/-- The vertical action of the earlier transposition is the case n = 2. -/
def swap : Perm 2 where
  toFun i := if i = 0 then 1 else 0
  invFun i := if i = 0 then 1 else 0
  left := by decide
  right := by decide

theorem swap_agrees :
    ((view (loop swap)).map (0,0) (0,1) (Fin.le_refl _)).val =
      (Examples.loop.map (0,0) (0,1) (Fin.le_refl _)).val := by
  apply funext
  intro i
  change Fin 3 at i
  match i with
  | 0 | 1 | 2 => rfl

/-- A right homotopy in the one-object nerve has a degenerate last edge. -/
def RightHomotopy (s t : Perm n) : Prop :=
  ∃ d : B n 2, d.edge 0 1 (by decide) = s ∧
    d.edge 1 2 (by decide) = Iso.refl _ ∧ d.edge 0 2 (by decide) = t

theorem rightHomotopy_iff (s t : Perm n) : RightHomotopy s t ↔ s = t := by
  constructor
  · rintro ⟨d, a, b, c⟩
    have e := d.mul 0 1 2 (by decide) (by decide)
    rw [a, b, c] at e
    exact e
  · rintro rfl
    let d := frames (m := 2) fun i => if i = 0 then Iso.refl _ else s
    exact ⟨d, rfl, rev_cancel _, rfl⟩

end ModalFin.Symmetry
