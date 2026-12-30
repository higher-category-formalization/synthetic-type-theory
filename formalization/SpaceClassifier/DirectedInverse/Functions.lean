import DirectedInverse.Name

/-!
# Reading and writing functions over space codes

The source and target use the same small slots as the ordinary classifier.
The classifying function object stores its endpoints together with an
equality. The maps below absorb the corresponding changes of context.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}

abbrev src := (fst _ _).comp (Sec.drop Maps.endpoints Action.codes.{u})
abbrev tgt := (snd _ _).comp (Sec.drop Maps.endpoints Action.codes.{u})
abbrev funMap := (Sec.var Maps.endpoints Action.codes.{u}).map

theorem src_eq : Maps.source.comp funMap.{u} = embed.comp src :=
  congrArg Maps.left.comp (Sec.var _ _).lies

theorem tgt_eq : Maps.target.comp funMap.{u} = embed.comp tgt :=
  congrArg Maps.right.comp (Sec.var _ _).lies

def wrap (d : Hom Γ Codes.U.{u}) (e : d = embed.comp a) :
    Double.Equiv (total a) (Sec.context Codes.d d) where
  hom := {
    app z := ⟨(z.val.1,⟨(d.app z.val.1,z.val.2),
      z.property.trans (congrArg horns.inclusion.app (Hom.at e z.val.1).symm)⟩),rfl⟩
    nat i j z := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (d.nat i j z.val.1) rfl))) }
  inv := {
    app z := ⟨(z.val.1,z.val.2.val.2),z.val.2.property.trans
      (congrArg horns.inclusion.app (z.property.trans (Hom.at e z.val.1)))⟩
    nat _ _ _ := rfl }
  left _ := rfl
  right z := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property.symm rfl)))

def read (s : Hom Γ Action.functions.{u}) :
    Hom (total (src.comp s)) (total (tgt.comp s)) :=
  (wrap _ (congrArg (fun z => Hom.comp z s) tgt_eq)).inv.comp
    ((Maps.total (Maps.read (funMap.comp s))).comp
      (wrap _ (congrArg (fun z => Hom.comp z s) src_eq)).hom)

theorem read_over (s : Hom Γ Action.functions.{u}) :
    (proj (tgt.comp s)).comp (read s) = proj (src.comp s) := rfl

def canonical (a : Hom Γ Spaces.{u}) := wrap (embed.comp a) (a := a) rfl

def body (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a) :
    Maps.FunctionOn (embed.comp a) (embed.comp b) :=
  ⟨(Sec.var _ _).map.comp ((canonical b).hom.comp (f.comp (canonical a).inv)),
    congrArg (fun g => (embed.comp b).comp (Hom.comp g (canonical a).inv)) e⟩

def pack (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a) :
    Hom Γ Action.functions :=
  Sec.extend (pair a b) ⟨Maps.pack (body f e),rfl⟩

theorem read_pack (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a) :
    read (pack f e) = f := by
  unfold read
  change (canonical b).inv.comp ((Maps.total (Maps.read (Maps.pack (body f e)))).comp
    (canonical a).hom) = f
  rw [Maps.read_pack]
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at e z).symm rfl)

theorem fun_ext {s t : Hom Γ Action.functions.{u}}
    (x : src.comp s = src.comp t) (y : tgt.comp s = tgt.comp t)
    (e : ∀ {m n} (z : Γ.level m n) a h h',
      ((read s).app ⟨(z,a),h⟩).val.2 = ((read t).app ⟨(z,a),h'⟩).val.2) : s = t := by
  have r : funMap.comp s = funMap.comp t := by
    apply Maps.ext
    · exact (congrArg (fun d => Hom.comp d s) src_eq).trans
        ((congrArg embed.comp x).trans (congrArg (fun d => Hom.comp d t) src_eq).symm)
    · exact (congrArg (fun d => Hom.comp d s) tgt_eq).trans
        ((congrArg embed.comp y).trans (congrArg (fun d => Hom.comp d t) tgt_eq).symm)
    intro m n z w h h'
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (Hom.at (Maps.read (funMap.comp s)).lies ⟨(z,w),h⟩).trans
        ((Hom.at ((congrArg (fun d => Hom.comp d s) tgt_eq).trans
          ((congrArg embed.comp y).trans (congrArg (fun d => Hom.comp d t) tgt_eq).symm)) z).trans
          (Hom.at (Maps.read (funMap.comp t)).lies ⟨(z,w),h'⟩).symm)
    · have eq (v : Hom Γ Action.functions.{u}) (hw : Codes.d.app w =
          Maps.source.app (funMap.app (v.app z))) :
          w.val.1 = (Maps.source.comp (funMap.comp v)).app z := hw
      have recode (v : Hom Γ Action.functions.{u}) (hw : Codes.d.app w =
          Maps.source.app (funMap.app (v.app z))) :
          generic.app w.val.2 = tests.inclusion.app (src.app (v.app z)) :=
        w.property.trans (congrArg horns.inclusion.app
          ((eq v hw).trans (Hom.at src_eq (v.app z))))
      have c (v : Hom Γ Action.functions.{u}) (hw : Codes.d.app w =
          Maps.source.app (funMap.app (v.app z))) :
          (((Maps.read (funMap.comp v)).map.app ⟨(z,w),hw⟩).val.2) =
            ((read v).app ⟨(z,w.val.2),recode v hw⟩).val.2 :=
        congrArg (fun q => ((Maps.read (funMap.comp v)).map.app q).val.2)
          (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (eq v hw) rfl))))
      exact (c s h).trans ((e z w.val.2 _ _).trans (c t h').symm)
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Prod.ext (Hom.at x z)
    (Hom.at y z)) (Hom.at r z))

theorem pack_read (s : Hom Γ Action.functions.{u}) : pack (read s) (read_over s) = s := by
  refine fun_ext ?_ ?_ ?_
  · rfl
  · rfl
  intro m n z c h h'
  exact congrArg (fun v => v.val.2) (Hom.at (read_pack (read s) (read_over s)) ⟨(z,c),h⟩)

abbrev universal := read (.id Action.functions.{u})

def inverse : Hom Action.functions.{u} Action.arrows :=
  curry (line universal (read_over _))

theorem inverse_start : Action.start.comp inverse.{u} = src :=
  (at_curry _ _).trans (initial universal (read_over _))

theorem inverse_finish : Action.finish.comp inverse.{u} = tgt :=
  (at_curry _ _).trans (final universal (read_over _))

theorem inverse_over : Action.endpoints.comp inverse.{u} = Sec.drop Maps.endpoints Action.codes :=
  Hom.ext fun z => Prod.ext (Hom.at inverse_start z) (Hom.at inverse_finish z)

theorem inverse_subst {X W : Double.{v}} (s : Hom X Action.functions.{u}) (k : Hom W X) :
    uncurry (inverse.comp (s.comp k)) = (uncurry (inverse.comp s)).comp
      (Families.over k intervalObject) := rfl

def input (s : Hom Γ Action.arrows.{u}) :
    Hom (total (Action.start.comp s)) Action.initialData :=
  Sec.extend (s.comp (proj _)) ⟨(decode _).tag,rfl⟩

theorem computes (s : Hom Γ Action.arrows.{u}) :
    (elt (Action.finish.comp s)).comp (read (Action.comparison.comp s)) =
      raw.comp (Action.value.map.comp (input s)) := by
  let d := (canonical (Action.start.comp s)).hom
  let r := (Sec.var generic horns.inclusion).map
  have e := congrArg (fun z => r.comp ((Sec.map z).comp d)) (Action.apply_at s)
  exact e


end
end RSTT.Simplicial.DirectedUniverse.Inverse
