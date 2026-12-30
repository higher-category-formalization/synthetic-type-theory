import TinyInterval.Reflection
import TinyInterval.Relative

/-! Preservation of pullbacks and the terminal object on strict presheaves. -/

universe u v w s t r

namespace TinyInterval.Reflection

structure Iso (X : Space.{u}) (Y : Space.{v}) where
  hom : Map X Y
  inv : Map Y X
  hom_inv : hom.comp inv = Map.ident Y
  inv_hom : inv.comp hom = Map.ident X

namespace Shift

variable {E : Space.{u}} {B : Space.{v}} {Y : Space.{w}}
    (q : Map E B) (f : Map Y B)

/-- Project the same family on the sieve to both sides of the cospan. -/
def project : Map (plus (q.over f)) ((onMap q).over (onMap f)) :=
  Map.pair (onMap (q.baseChange f)) (onMap (q.above f))
    (congrArg onMap (show q.comp (q.above f) = f.comp (q.baseChange f) from
      Map.ext fun _ x => x.property))

/-- Pair on the sieve itself. Its restrictions are the restrictions of
the two given families, with unchanged vertical substitutions. -/
def assemble : Map ((onMap q).over (onMap f)) (plus (q.over f)) where
  app _ z := Map.pair z.val.1 z.val.2 z.property
  natural _ _ := rfl

def pullback : Iso (plus (q.over f)) ((onMap q).over (onMap f)) where
  hom := project q f
  inv := assemble q f
  hom_inv := rfl
  inv_hom := rfl

/-- Iterate the two comparisons on the actual projection maps. -/
def pullbackL : Iso (L (q.over f)) ((Lmap q).over (Lmap f)) where
  hom := (project (onMap q) (onMap f)).comp (onMap (project q f))
  inv := (onMap (assemble q f)).comp (assemble (onMap q) (onMap f))
  hom_inv := rfl
  inv_hom := rfl

theorem first : ((Lmap q).baseChange (Lmap f)).comp (pullbackL q f).hom =
    Lmap (q.baseChange f) := rfl

theorem second : ((Lmap q).above (Lmap f)).comp (pullbackL q f).hom =
    Lmap (q.above f) := rfl

/-- Applying the comparison to a tuple of ordinary sections is the
tuple of their reflected images. -/
theorem pairL {X : Space.{s}} (b : Map X Y) (a : Map X E) (e : q.comp a = f.comp b) :
    (pullbackL q f).hom.comp (Lmap (Map.pair b a e)) =
      Map.pair (q := Lmap q) (f := Lmap f) (Lmap b) (Lmap a) (congrArg Lmap e) := rfl

variable {D : Space.{s}} {C : Space.{t}} {Z : Space.{r}} {q' : Map D C} {f' : Map Z C}
    (d : Map E D) (c : Map B C) (z : Map Y Z)
    (hd : q'.comp d = c.comp q) (hz : f'.comp z = c.comp f)

/-- The map of pullbacks induced by a map of cospans. -/
def along (hd : q'.comp d = c.comp q) (hz : f'.comp z = c.comp f) :
    Map (q.over f) (q'.over f') :=
  Map.pair (z.comp (q.baseChange f)) (d.comp (q.above f)) (by
    apply Map.ext
    intro P x
    exact (congrArg (fun g => Map.app g P x.val.2) hd).trans
      ((congrArg (c.app P) x.property).trans (congrArg (fun g => Map.app g P x.val.1) hz.symm)))

theorem natural :
    (pullback q' f').hom.comp (onMap (along q f d c z hd hz)) =
      (along (onMap q) (onMap f) (q' := onMap q') (f' := onMap f')
        (onMap d) (onMap c) (onMap z) (congrArg onMap hd) (congrArg onMap hz)).comp
          (pullback q f).hom := rfl

theorem naturalL :
    (pullbackL q' f').hom.comp (Lmap (along q f d c z hd hz)) =
      (along (Lmap q) (Lmap f) (q' := Lmap q') (f' := Lmap f')
        (Lmap d) (Lmap c) (Lmap z) (congrArg Lmap hd) (congrArg Lmap hz)).comp
          (pullbackL q f).hom := rfl

theorem eta_pullback :
    (pullbackL q f).hom.comp (eta (q.over f)) =
      along q f (q' := Lmap q) (f' := Lmap f)
        (eta E) (eta B) (eta Y) (eta_natural q) (eta_natural f) := rfl

end Shift

/-- Terminality tested against parameters in universe `k`. -/
def IsTerminal.{k,l} (T : Space.{l}) : Prop :=
  ∀ X : Space.{k}, ∃ a : Map X T, ∀ b : Map X T, b = a

abbrev terminal : Space.{0} where
  obj _ := Unit
  res _ := id
  res_id _ := rfl
  res_comp _ _ _ := rfl

def forget (X : Space.{u}) : Map X terminal :=
  ⟨fun _ _ => (), fun _ _ => rfl⟩

theorem isTerminal : IsTerminal.{u,0} terminal :=
  fun X => ⟨forget X, fun _ => Map.ext fun _ _ => rfl⟩

/-- Testing terminality on small parameters suffices since the sieves are small.
One global point supplies a matching family for every cell. -/
theorem IsTerminal.step {T : Space.{u}} (h : IsTerminal.{0,u} T) :
    IsTerminal.{s,u} (plus T) := by
  intro X
  obtain ⟨a, _⟩ := h terminal
  refine ⟨(unitPlus T).comp (a.comp (forget X)), fun b => Map.ext fun P x => ?_⟩
  obtain ⟨_, uniq⟩ := h (sieve P)
  exact (uniq _).trans (uniq _).symm

theorem IsTerminal.reflector {T : Space.{u}} (h : IsTerminal.{0,u} T) :
    IsTerminal.{s,u} (L T) := h.step.step

/-- The comparison to the singleton presheaf has inverse the reflection unit. -/
def terminalIso : Iso (L terminal) terminal where
  hom := forget _
  inv := eta terminal
  hom_inv := rfl
  inv_hom := rfl

end TinyInterval.Reflection
