import ReedyModel.Parameter.Horn
import ReedyModel.Parameter.Telescope

/-!
# A third edge and a triangle with all three prescribed sides

The longer telescope presents the total space of the type of composites.
The third edge is recovered by restricting the triangle to the diagonal.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting.TriangleData
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open HornData
universe u
noncomputable section
variable {W V E : Double.{u}} (h : IsReedyFibrant (obj E))

def chord := Edge.type h (source h) (target h)
abbrev down := (chord h).projection
abbrev diagonal := Edge.read h (source h) (target h) (.id _)
abbrev sides := spine h (down h)

theorem fromSource : src (diagonal h) = src (sides h).f :=
  (Edge.fromPoint h (source h) (target h) (.id _)).trans (left h (down h)).symm

theorem toTarget : tgt (diagonal h) = tgt (sides h).g :=
  (Edge.toPoint h (source h) (target h) (.id _)).trans (right h (down h)).symm

def frame := (sides h).frame (diagonal h) (fromSource h) (toTarget h)

def triangles := ext h Segal.rimIn (frame h)
abbrev space := (triangles h).total
abbrev forgetTriangle := (triangles h).projection
abbrev project := (down h).comp (forgetTriangle h)
abbrev longIn := rimIn.comp long

def outer (r : Hom (prod W Triangle) E) : Path W E := r.comp (base W longIn)
def restrictHorn (r : Hom (prod W Triangle) E) : Hom (prod W Horn) E :=
  r.comp (base W hornIn)

theorem wall_iff (q : Hom W (chord h).total) (r : Hom (prod W Triangle) E) :
    r.comp (base W rimIn) = (frame h).comp (over q Rim) ↔
      outer r = Edge.read h (source h) (target h) q ∧
      restrictHorn r = (spine h ((down h).comp q)).elbow := by
  have t : ((frame h).comp (over q Rim)).comp (base W long) =
      Edge.read h (source h) (target h) q :=
    congrArg (fun k => Hom.comp k (over q Line))
      ((sides h).on_long (diagonal h) (fromSource h) (toTarget h))
  have k : ((frame h).comp (over q Rim)).comp (base W short) =
      (spine h ((down h).comp q)).elbow :=
    (congrArg (fun k => Hom.comp k (over q Horn))
      ((sides h).on_short (diagonal h) (fromSource h) (toTarget h))).trans
      ((sides h).elbow_pull q).symm
  constructor
  · intro e
    exact ⟨(congrArg (fun f => Hom.comp f (base W long)) e).trans t,
      (congrArg (fun f => Hom.comp f (base W short)) e).trans k⟩
  · rintro ⟨l,s⟩
    exact rimCover.ext (l.trans t.symm) (s.trans k.symm)

def diagram (a : Hom W (space h)) : Hom (prod W Triangle) E :=
  openAt h Segal.rimIn (frame h) a

theorem sides_at (a : Hom W (space h)) :
    outer (diagram h a) = Edge.read h (source h) (target h) ((forgetTriangle h).comp a) ∧
    restrictHorn (diagram h a) = (spine h ((project h).comp a)).elbow :=
  (wall_iff h _ _).mp (wall h Segal.rimIn (frame h) a)

theorem diagram_ext {a b : Hom W (space h)} (e : diagram h a = diagram h b) : a = b := by
  have f := ((sides_at h a).2.symm.trans (congrArg restrictHorn e)).trans (sides_at h b).2
  have s := (Spine.read_elbow _).symm.trans ((congrArg Spine.read f).trans (Spine.read_elbow _))
  have d := ((sides_at h a).1.symm.trans (congrArg outer e)).trans (sides_at h b).1
  exact inject h Segal.rimIn (frame h)
    (inject h endIn (ends (source h) (target h)) (injective h s) d) e

theorem represents (r : Hom (prod W Triangle) E) :
    ∃ a : Hom W (space h), diagram h a = r := by
  let s := Spine.read (restrictHorn r)
  let u := realize h s
  have k : spine h u = s := spine_realize h s
  have x : src (outer r) = (source h).comp u :=
    (congrArg (fun q => src (Spine.f q)) k.symm).trans (left h u)
  have z : tgt (outer r) = (target h).comp u :=
    (congrArg (fun q => tgt (Spine.g q)) k.symm).trans (right h u)
  let q := Edge.make h (source h) (target h) u (outer r) x z
  have b := (wall_iff h q r).mpr
    ⟨(Edge.computes h (source h) (target h) u (outer r) x z).symm,
      ((congrArg Spine.elbow k).trans (Spine.elbow_read _)).symm⟩
  exact ⟨fill h Segal.rimIn (frame h) q r b,fill_open h Segal.rimIn (frame h) q r b⟩

def value : Hom (space h) (Double.power Triangle E) := (fresh (triangles h)).map

def asTriangle : Double.Equiv (space h) (Double.power Triangle E) :=
  let u := represents h (uncurry (Hom.id (Double.power Triangle E)))
  let q := u.choose
  have e : (value h).comp q = .id _ := uncurry_inj u.choose_spec
  have l : q.comp (value h) = .id _ := diagram_ext h
    (congrArg uncurry (congrArg (fun f => Hom.comp f (value h)) e))
  ⟨value h,q,Hom.at l,Hom.at e⟩

def comparison : Comparison (project h) (rs55 E) where
  source := asTriangle h
  target := asHorn h
  comm z := Hom.at (uncurry_inj (f := (toHorn h).comp (project h))
    (g := (rs55 E).comp (value h))
    ((toHorn_at h (project h)).trans (sides_at h (.id _)).2.symm)) z

end
end RSTT.Simplicial.Split.Parameter.Pasting.TriangleData
