/-
Dedekind cubical spaces and the external tiny interval adjunction.
The site consists of finite Boolean powers and finite nonempty ordinals.
-/

universe u v w

namespace TinyInterval

/-- All vertices of the n-dimensional cube, with the last coordinate outermost. -/
def Vertex : Nat → Type
  | 0 => Unit
  | n + 1 => Vertex n × Bool

/-- The product order, with false below true on each coordinate. -/
def Below : {n : Nat} → Vertex n → Vertex n → Prop
  | 0, _, _ => True
  | _ + 1, x, y => Below x.1 y.1 ∧ (x.2 = true → y.2 = true)

theorem Below.refl {n : Nat} (x : Vertex n) : Below x x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih x.1,id⟩

/-- Objects of the product of the Dedekind cube category with the simplex category. -/
structure Cell where
  dim : Nat
  degree : Nat

namespace Cell

/-- The product with the interval in the cube direction. -/
def next (P : Cell) : Cell := ⟨P.dim + 1, P.degree⟩

/-- A map of cubes is any monotone map, with arbitrary symmetries,
contractions and connections. The simplicial direction is independent. -/
structure Hom (P Q : Cell) where
  cube : Vertex P.dim → Vertex Q.dim
  simplex : Fin (P.degree + 1) → Fin (Q.degree + 1)
  cube_mono : ∀ {x y}, Below x y → Below (cube x) (cube y)
  simplex_mono : ∀ {i j}, i ≤ j → simplex i ≤ simplex j

variable {P Q R S : Cell}

@[ext] theorem Hom.ext {f g : Hom P Q} (a : ∀ x, f.cube x = g.cube x)
    (b : ∀ i, f.simplex i = g.simplex i) : f = g := by
  cases f
  cases g
  cases funext a
  cases funext b
  rfl

def ident (P : Cell) : Hom P P := ⟨id, id, fun h => h, fun h => h⟩

def thenMap (f : Hom P Q) (g : Hom Q R) : Hom P R :=
  ⟨g.cube ∘ f.cube, g.simplex ∘ f.simplex,
   fun h => g.cube_mono (f.cube_mono h), fun h => g.simplex_mono (f.simplex_mono h)⟩

scoped infixr:80 " ≫ " => thenMap

/-- Extend a substitution by an untouched final interval variable. -/
def lift (f : Hom P Q) : Hom P.next Q.next where
  cube x := (f.cube x.1, x.2)
  simplex := f.simplex
  cube_mono h := ⟨f.cube_mono h.1, h.2⟩
  simplex_mono := f.simplex_mono

def drop (P : Cell) : Hom P.next P where
  cube x := x.1
  simplex := id
  cube_mono h := h.1
  simplex_mono h := h

/-- The represented interval, evaluated independently of the simplex degree. -/
structure Coord (P : Cell) where
  val : Vertex P.dim → Bool
  mono : ∀ {x y}, Below x y → val x = true → val y = true

def Coord.pull (i : Coord Q) (f : Hom P Q) : Coord P :=
  ⟨i.val ∘ f.cube, fun h => i.mono (f.cube_mono h)⟩

def axis (P : Cell) : Coord P.next := ⟨fun x => x.2, fun h => h.2⟩

def graph (i : Coord P) : Hom P P.next where
  cube x := (x, i.val x)
  simplex := id
  cube_mono h := ⟨h, i.mono h⟩
  simplex_mono h := h

theorem graph_drop (i : Coord P) : graph i ≫ drop P = ident P := rfl
theorem graph_pull (f : Hom P Q) (i : Coord Q) :
    graph (i.pull f) ≫ lift f = f ≫ graph i := rfl
theorem graph_axis (P : Cell) : graph (axis P) ≫ lift (drop P) = ident P.next := rfl

end Cell

open Cell

/-- A simplicial presheaf on finite Dedekind cubes, written in uncurried form. -/
structure Space where
  obj : Cell → Type u
  res : ∀ {P Q}, Hom P Q → obj Q → obj P
  res_id : ∀ {P} (x : obj P), res (ident P) x = x
  res_comp : ∀ {P Q R} (f : Hom P Q) (g : Hom Q R) (x : obj R),
    res f (res g x) = res (f ≫ g) x

/-- Maps commute with both cubical and simplicial restriction. -/
structure Map (X : Space.{u}) (Y : Space.{v}) where
  app : ∀ P, X.obj P → Y.obj P
  natural : ∀ {P Q} (f : Hom P Q) (x : X.obj Q),
    app P (X.res f x) = Y.res f (app Q x)

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

@[ext] theorem Map.ext {f g : Map X Y} (e : ∀ P x, f.app P x = g.app P x) : f = g := by
  cases f
  cases g
  cases funext (fun P => funext (e P))
  rfl

def Map.ident (X : Space) : Map X X := ⟨fun _ => id, fun _ _ => rfl⟩

def Map.comp (g : Map Y Z) (f : Map X Y) : Map X Z where
  app P := g.app P ∘ f.app P
  natural a x := by simp only [Function.comp_apply, f.natural, g.natural]

/-- The actual pointwise product with the interval. -/
abbrev cylinder (X : Space.{u}) : Space.{u} where
  obj P := X.obj P × Coord P
  res f p := (X.res f p.1, p.2.pull f)
  res_id x := by rw [X.res_id]; rfl
  res_comp f g x := by rw [X.res_comp]; rfl

def cylinderMap (f : Map X Y) : Map (cylinder X) (cylinder Y) where
  app P p := (f.app P p.1, p.2)
  natural a p := by exact Prod.ext (f.natural a p.1) rfl

/-- Evaluation at the cube with one additional coordinate. -/
abbrev power (X : Space.{u}) : Space.{u} where
  obj P := X.obj P.next
  res f := X.res (lift f)
  res_id x := X.res_id x
  res_comp f g := X.res_comp (lift f) (lift g)

def powerMap (f : Map X Y) : Map (power X) (power Y) where
  app P := f.app P.next
  natural a := f.natural (lift a)

def curry (f : Map (cylinder X) Y) : Map X (power Y) where
  app P x := f.app P.next (X.res (drop P) x, axis P)
  natural {P Q} a x := by
    change f.app P.next (X.res (drop P) (X.res a x), _) =
      Y.res (lift a) (f.app Q.next _)
    rw [← f.natural, X.res_comp]
    change _ = f.app P.next (X.res (lift a) (X.res (drop Q) x), _)
    rw [X.res_comp]
    rfl

def uncurry (g : Map X (power Y)) : Map (cylinder X) Y where
  app P p := Y.res (graph p.2) (g.app P p.1)
  natural {P Q} a p := by
    change Y.res (graph (p.2.pull a)) (g.app P (X.res a p.1)) = _
    rw [g.natural]
    change Y.res _ (Y.res (lift a) _) = _
    rw [Y.res_comp, graph_pull, Y.res_comp]

theorem uncurry_curry (f : Map (cylinder X) Y) : uncurry (curry f) = f := by
  apply Map.ext
  intro P p
  change Y.res (graph p.2) (f.app P.next (X.res (drop P) p.1, axis P)) = _
  rw [← f.natural]
  change f.app P (X.res (graph p.2) (X.res (drop P) p.1), _) = _
  rw [X.res_comp, graph_drop, X.res_id]
  rfl

theorem curry_uncurry (g : Map X (power Y)) : curry (uncurry g) = g := by
  apply Map.ext
  intro P x
  change Y.res (graph (axis P)) (g.app P.next (X.res (drop P) x)) = _
  rw [g.natural]
  change Y.res _ (Y.res (lift (drop P)) _) = _
  rw [Y.res_comp, graph_axis, Y.res_id]

theorem curry_natural_left (h : Map X Y) (f : Map (cylinder Y) Z) :
    curry (f.comp (cylinderMap h)) = (curry f).comp h := by
  apply Map.ext
  intro P x
  change f.app P.next (h.app _ (X.res (drop P) x), _) = _
  rw [h.natural]
  rfl

theorem curry_natural_right (f : Map (cylinder X) Y) (h : Map Y Z) :
    curry (h.comp f) = (powerMap h).comp (curry f) := rfl

/-- Precomposition gives a strict proof of preservation of pointwise
injections. -/
theorem power_injective (f : Map X Y)
    (h : ∀ P (x y : X.obj P), f.app P x = f.app P y → x = y)
    (P : Cell) (x y : (power X).obj P) :
    (powerMap f).app P x = (powerMap f).app P y → x = y :=
  h P.next x y


end TinyInterval
