import ModalUniverses.BasedArrows

/-! Covariant elimination for an arbitrary space code. The two laws
use the same relative lift comparison as diagram naturality. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams.Yoneda
variable {C W Z : Double.{u+1}} (x : Hom Split.terminal.{u+1} C)
variable (F : Hom C Spaces.{u})

abbrev family := F.comp (target x)
abbrev maps := Sections.obj pointed (family x F)
abbrev point := (family x F).comp (root x)
abbrev values := Sec.context pointed (point x F)

def basepoint (W : Double.{u+1}) := pair (.id W) ((root x).comp (Split.forget W))
def evaluate : Hom (maps x F) (values x F) :=
  Sec.extend (Split.forget _) ((Sections.body (.id (maps x F))).pull (basepoint x _))

def move (W : Double.{u+1}) : Hom (prod (prod W (based x)) intervalObject) (based x) :=
  (extendAlong x).comp (over (snd W (based x)) intervalObject)

theorem move₀ (W : Double.{u+1}) :
    face (move x W) 0 = (root x).comp (Split.forget _) :=
  congrArg (fun f => Hom.comp f (snd W (based x))) (origin x)

theorem move₁ (W : Double.{u+1}) : face (move x W) 1 = snd W (based x) :=
  congrArg (fun f => Hom.comp f (snd W (based x))) (finish x)

def sectionAt (v : Sec pointed ((point x F).comp (Split.forget W))) :
    Sections.At pointed (family x F) W :=
  let l := move x W
  let a := family x F
  let y : Fiber a l 0 := ⟨v.map.comp (fst _ _),
    (congrArg (fun f => Hom.comp f (fst _ (based x))) v.lies).trans
      (congrArg a.comp (move₀ x W).symm)⟩
  let z := push a l y
  ⟨z.map,z.lies.trans (congrArg a.comp (move₁ x W))⟩

theorem sectionAt_pull (v : Sec pointed ((point x F).comp (Split.forget W))) (p : Hom Z W) :
    (sectionAt x F v).pull (over p (based x)) = sectionAt x F (v.pull p) := by
  unfold sectionAt
  dsimp only
  apply Sec.ext
  exact congrArg Sec.map (push_pull (family x F) (move x W) _ (over p (based x)))

def extend : Hom (values x F) (maps x F) :=
  Sections.bind (sectionAt x F (Sec.var pointed (point x F)))

theorem computes (t : Hom W (values x F)) :
    Sections.body ((extend x F).comp t) =
      sectionAt x F ((Sec.var pointed (point x F)).pull t) :=
  (congrArg (fun s => Sec.pull s (over t (based x)))
    (Sections.beta (sectionAt x F (Sec.var pointed (point x F))))).trans
      (sectionAt_pull x F _ t)

def slide (W : Double.{u+1}) :
    Hom (prod (prod W (based x)) intervalObject) (prod W (based x)) :=
  pair ((fst W (based x)).comp (fst _ _)) (move x W)

theorem slide₀ (W : Double.{u+1}) :
    face (slide x W) 0 = (basepoint x W).comp (fst W (based x)) :=
  Hom.ext fun z => Prod.ext rfl (Hom.at (move₀ x W) z)

theorem slide₁ (W : Double.{u+1}) : face (slide x W) 1 = .id _ :=
  Hom.ext fun z => Prod.ext rfl (Hom.at (move₁ x W) z)

/-- In the context of an arbitrary section the moving prefix of the
input arrow gives a lift with the original section as its final value. -/
theorem recover (s : Sections.At pointed (family x F) W) :
    Nonempty (Pointed.Relative ((family x F).comp (snd W (based x)))
      (sectionAt x F (s.pull (basepoint x W))).map s.map) := by
  let a := family x F
  let l := move x W
  let t : Sec pointed (a.comp l) := s.pull (slide x W)
  let y : Fiber a l 0 := ⟨s.map.comp ((basepoint x W).comp (fst W (based x))),
    (congrArg (fun f => Hom.comp f (fst W (based x))) (s.pull (basepoint x W)).lies).trans
      (congrArg a.comp (move₀ x W).symm)⟩
  have j : t.pull (pinAt _ 0) = y := Sec.ext (congrArg s.map.comp (slide₀ x W))
  have h := Diagrams.unique (a:=a) l (x:=y) (y:=push a l y) (z:=t.pull (pinAt _ 1))
    ⟨travel _ _ _,starts _ _ _,rfl⟩ ⟨t,j,rfl⟩
  have k : (t.pull (pinAt _ 1)).map = s.map := congrArg s.map.comp (slide₁ x W)
  obtain ⟨p⟩ := h
  exact ⟨⟨⟨p.run,p.start,p.finish.trans k⟩,p.fixed.trans
    (congrArg (fun f => Hom.comp (a.comp f) (fst _ Vertical.interval)) (move₁ x W))⟩⟩

theorem eta : Nonempty (Deformation ((extend x F).comp (evaluate x F)) (.id _)) := by
  obtain ⟨h⟩ := recover x F (Sections.body (.id (maps x F)))
  exact ⟨Sections.abstractPath ⟨h.run,h.start.trans
    (congrArg Sec.map (computes x F (evaluate x F))).symm,h.finish⟩ h.fixed⟩

theorem stationary (W : Double.{u+1}) :
    (move x W).comp (over (basepoint x W) intervalObject) =
      ((root x).comp (Split.forget W)).comp (fst W intervalObject) := by
  let g := (over ((root x).comp (Split.forget W)) intervalObject)
  apply based_ext
  refine (path x g).trans ?_
  have h : (meet (based x)).comp (over g intervalObject) =
      g.comp (meet W) := rfl
  have r : (edge x).comp g = (x.comp (Split.forget W)).comp (fst W intervalObject) :=
    congrArg (fun k => Hom.comp k (over (Split.forget W) intervalObject)) (refl x)
  exact ((congrArg (edge x).comp h).trans (congrArg (fun k => Hom.comp k (meet W)) r)).trans
    (congrArg (fun k => Hom.comp k (over (Split.forget (prod W intervalObject)) intervalObject))
      (refl x).symm)

/-- Computation at the identity. The chosen lift of the constant line
is compared to its constant lift. No strict unit law is assumed. -/
theorem restore (v : Sec pointed ((point x F).comp (Split.forget W))) :
    Nonempty (Pointed.Relative ((point x F).comp (Split.forget W))
      ((sectionAt x F v).map.comp (basepoint x W)) v.map) := by
  let a := family x F
  let l := move x W
  let p := basepoint x W
  let y : Fiber a l 0 := ⟨v.map.comp (fst _ _),
    (congrArg (fun f => Hom.comp f (fst _ (based x))) v.lies).trans
      (congrArg a.comp (move₀ x W).symm)⟩
  let m := l.comp (over p intervalObject)
  let t : Sec pointed (a.comp m) := ⟨v.map.comp (fst _ _),
    (congrArg (fun f => Hom.comp f (fst W intervalObject)) v.lies).trans
      (congrArg a.comp (stationary x W).symm)⟩
  have h := Diagrams.unique (a:=a) m (x:=y.pull p) (y:=(push a l y).pull p)
    (z:=t.pull (pinAt _ 1)) ⟨(travel a l y).pull (over p intervalObject),
      congrArg (fun s => Sec.pull s p) (starts a l y),rfl⟩ ⟨t,rfl,rfl⟩
  obtain ⟨d⟩ := h
  exact ⟨⟨d.toDeformation,d.fixed.trans (congrArg
    (fun f => Hom.comp (a.comp (f.comp p)) (fst _ Vertical.interval)) (move₁ x W))⟩⟩

theorem beta : Nonempty (Deformation ((evaluate x F).comp (extend x F)) (.id _)) := by
  let V := values x F
  let v := Sec.var pointed (point x F)
  obtain ⟨h⟩ := restore x F (W:=V) v
  let z : Hom (prod V Vertical.interval) V := Sec.extend (Split.forget _) ⟨h.run,h.fixed⟩
  have e := congrArg (fun s => Hom.comp (Sec.map s) (basepoint x V))
    (Sections.beta (sectionAt x F (W:=V) v))
  exact ⟨⟨z,Hom.ext fun t => Subtype.ext (Prod.ext rfl (Hom.at (h.start.trans e.symm) t)),
    Hom.ext fun t => Subtype.ext (Prod.ext rfl (Hom.at h.finish t))⟩⟩

theorem equivalence : Levelwise (evaluate x F) :=
  Deformation.weak (eta x F).some (beta x F).some

end Diagrams.Yoneda
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
