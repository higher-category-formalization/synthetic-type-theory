import CubicalReflection.Site

/-!
# A cube site with extra substitutions invisible to the simplex probes

On a comparable pair the second component has no choice. Thus all
maps out of a chain are still ordinary monotone maps. An ordinary
substitution extends by acting on each coordinate.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000


structure Object where
  shape : Shape

abbrev Points (X : Object) := X.shape.points

structure Map (X Y : Object) where
  base : Points X →o Points Y
  pair : Points X × Points X → Points Y × Points Y
  agrees : ∀ x y, x ≤ y ∨ y ≤ x → pair (x,y) = (base x,base y)

variable {X Y Z W : Object}

@[ext] theorem Map.ext {f g : Map X Y}
    (b : ∀ x, f.base x = g.base x) (p : ∀ x y, f.pair (x,y) = g.pair (x,y)) : f = g := by
  have q : f.base = g.base := by apply OrderHom.ext; exact funext b
  have r : f.pair = g.pair := funext fun ⟨x,y⟩ => p x y
  cases f; cases g; congr

def standard (f : Points X →o Points Y) : Map X Y :=
  ⟨f,Prod.map f f,fun _ _ _ => rfl⟩

def compose (f : Map X Y) (g : Map Y Z) : Map X Z where
  base := g.base.comp f.base
  pair := g.pair ∘ f.pair
  agrees x y c := by
    dsimp only [Function.comp_apply]
    rw [f.agrees x y c]
    exact g.agrees _ _ (c.imp (fun h => f.base.monotone h) (fun h => f.base.monotone h))

instance : SmallCategory Object where
  Hom := Map
  id X := standard OrderHom.id
  comp := compose

abbrev ordinary : Shape ⥤ Object where
  obj P := ⟨P⟩
  map f := standard f
  map_id _ := rfl
  map_comp _ _ := rfl

def forget : Object ⥤ Shape where
  obj X := X.shape
  map f := f.base

abbrev chain := Shape.incl ⋙ ordinary
abbrev cube (n : Nat) := ordinary.obj (Shape.cube n)
abbrev unit := cube 0
abbrev I := ordinary.obj Shape.interval
abbrev next (X : Object) := ordinary.obj X.shape.next

theorem rigid {X : Object} (h : ∀ x y : Points X, x ≤ y ∨ y ≤ x) (f : X ⟶ Y) :
    f = standard f.base := Map.ext (fun _ => rfl) (fun x y => f.agrees x y (h x y))

theorem chain_rigid {d : SimplexCategory} (f : chain.obj d ⟶ Y) : f = standard f.base :=
  rigid (X := chain.obj d) (fun x y => le_total (α := Fin (d.len + 1)) x y) f

instance : chain.Full where
  map_surjective f := ⟨SimplexCategory.mkHom f.base,(chain_rigid f).symm⟩

instance : chain.Faithful where
  map_injective h := Shape.incl.map_injective (congrArg forget.map h)

theorem retract (P : Object) :
    ∃ (n : ℕ) (s : P ⟶ cube n) (r : cube n ⟶ P), s ≫ r = 𝟙 _ := by
  obtain ⟨n,s,r,h⟩ := Shape.retract P.shape
  exact ⟨n,ordinary.map s,ordinary.map r,(ordinary.map_comp s r).symm.trans
    ((congrArg ordinary.map h).trans (ordinary.map_id _))⟩

def toPoint (X : Object) : X ⟶ unit :=
  standard (show Points X →o Fin 1 from OrderHom.const _ (0 : Fin 1))

theorem toPoint_unique (p : X ⟶ unit) : p = toPoint X := by
  apply Map.ext
  · exact fun _ => Subsingleton.elim (α := Fin 1) _ _
  · exact fun _ _ => Subsingleton.elim (α := Fin 1 × Fin 1) _ _

def drop (X : Object) : next X ⟶ X := ordinary.map (Shape.drop _)
def axis (X : Object) : next X ⟶ I := ordinary.map (Shape.axis _)

def tuple (f : X ⟶ Y) (i : X ⟶ I) : X ⟶ next Y where
  base := show Points X →o Points Y × Fin 2 from f.base.prod i.base
  pair z := ((f.pair z |>.1,i.pair z |>.1),(f.pair z |>.2,i.pair z |>.2))
  agrees x y c := by rw [f.agrees x y c,i.agrees x y c]; rfl

@[reassoc] theorem tuple_drop (f : X ⟶ Y) (i : X ⟶ I) :
    tuple f i ≫ drop Y = f := rfl

@[reassoc] theorem tuple_axis (f : X ⟶ Y) (i : X ⟶ I) :
    tuple f i ≫ axis Y = i := rfl

theorem tuple_eta (f : X ⟶ next Y) : tuple (f ≫ drop Y) (f ≫ axis Y) = f := rfl

def extend : Object ⥤ Object where
  obj X := next X
  map {X Y} f := tuple (drop X ≫ f) (axis X)

def graph (i : X ⟶ I) := tuple (𝟙 X) i

@[reassoc] theorem graph_drop (i : X ⟶ I) : graph i ≫ drop X = 𝟙 _ := rfl

end
end RSTT.IntervalSite
