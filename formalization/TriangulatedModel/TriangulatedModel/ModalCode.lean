import TriangulatedModel.NamedMode
import TriangulatedModel.SmallMode
import TriangulatedModel.SmallReplacement

/-!
# Small modal families

Choose a small injective replacement of the image of the generic
family. Its code is chosen once, so every substitution law on names
is an equality of arrows. The introduction maps satisfy the stronger
relative lifting property after further modes.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Modal

open Universe Universe.Split
local instance : Fibration generic.{u} := Universe.fibration

variable {F G : Cubes.{u+1} ⥤ Cubes.{u+1}} (h : Stable F) (b : Bounded F)

theorem exists_small (h : Stable F) (b : Bounded F) :
    ∃ r : Replacement (Over.mk (F.map generic.{u})), IsSmall r.q.hom := by
  obtain ⟨V,q,j,w,e,t,m⟩ := small_replacement _ (b _ Universe.small)
    (h.rows _ (fun d => Rows.component _ Universe.fibration d))
  obtain ⟨c,s⟩ := (mem_trivialCofibrations_iff _).mp m
  exact ⟨⟨Over.mk q,Over.homMk j w,(cof_iff _).mp c,s,t⟩,e⟩

def smallFactor (h : Stable F) (b : Bounded F) : Replacement (Over.mk (F.map generic)) :=
  (exists_small h b).choose

theorem coded (h : Stable F) (b : Bounded F) : HasCode (smallFactor h b).q.hom :=
  (recognized _).mpr ⟨(exists_small h b).choose_spec,(smallFactor h b).fib⟩

def operator (h : Stable F) (b : Bounded F) : F.obj Universe.U ⟶ Universe.U :=
  (coded h b).choose

def tag (h : Stable F) (b : Bounded F) : (smallFactor h b).q.left ⟶ Total :=
  (coded h b).choose_spec.choose

theorem cartesian (h : Stable F) (b : Bounded F) :
    IsPullback (tag h b) (smallFactor h b).q.hom generic (operator h b) :=
  (coded h b).choose_spec.choose_spec

variable {E X Y : Cubes.{u+1}} {d : E ⟶ X} {c : X ⟶ Universe.U.{u}} {k : E ⟶ Total.{u}}

def code (h : Stable F) (b : Bounded F) (c : X ⟶ Universe.U) : F.obj X ⟶ Universe.U :=
  F.map c ≫ operator h b

theorem code_subst (h : Stable F) (b : Bounded F) (c : X ⟶ Universe.U) (f : Y ⟶ X) :
    code h b (f ≫ c) = F.map f ≫ code h b c := by
  rw [code,code,F.map_comp,Category.assoc]

variable [F.IsRightAdjoint] (s : IsPullback k d generic c)

theorem decode (s : IsPullback k d generic c) :
    IsPullback (second (context F c) (smallFactor h b).q ≫ tag h b)
      (named h (smallFactor h b) s).q.hom generic (code h b c) :=
  (IsPullback.of_hasPullback (F.map c) (smallFactor h b).q.hom).flip.paste_horiz (cartesian h b)

theorem small_anodyne (s : IsPullback k d generic c)
    (g : Stable G) (z : Over (G.obj (F.obj X))) :
    trivialCofibrations _ ((act (step G (named h (smallFactor h b) s).i)).app z).left := by
  have := ((recognized _).mp ⟨c,k,s⟩).2
  exact named_anodyne h (smallFactor h b) s g z

section
local instance : discrete.{u+1}.IsRightAdjoint := shapeDiscrete.isRightAdjoint

def flatType (s : IsPullback k d generic c) : Replacement (Over.mk (discrete.map d)) :=
  named flat (smallFactor flat flat_bounded) s

theorem flat_code (s : IsPullback k d generic c) :
    HasCode (flatType s).q.hom := ⟨_,_,decode flat flat_bounded s⟩

theorem flat_sharp (s : IsPullback k d generic c) (z : Over (sharp.obj (discrete.obj X))) :
    trivialCofibrations _ ((act (step sharp (flatType s).i)).app z).left :=
  small_anodyne flat flat_bounded s sharpStable z

end
end Modal
end RSTT.Triangulated
