import OpenReedy.Determinacy

/-!
# Figure 3 in a tagged environment

Each branch is read only on its guard. On the intersection, determinacy
in the common family identifies the two restricted sections with a
single supplied value. The glued section itself is the geometric one.
-/
namespace RSTT.Simplicial.Split.Open.Glue
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section

variable {L : Profile} {t : Table.{u} L} {n m : Nat}
  {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {H : Language sig} {D : Base H n} {Γ : Ctx sig n m}
  {p q : Tope sig n} {a b a' b' : Tm sig n m} {A : Ty sig n m}
  {T : FamilyAt X}

/-- Inclusion of subcontexts supplied by a derivation of the weaker guard. -/
def narrow (e : Env B m X) (h : Holds (B.add q) p) :
    Hom (Geometry.face e.pts q) (Geometry.face e.pts p) :=
  ⟨fun z => ⟨z.val,trueAt ((e.faceAt q).pts.app z).2 h⟩,fun _ _ _ => rfl⟩

theorem restrict (h : Holds (B.add q) p) {v : Elem (Geometry.face e.pts p)}
    (x : Eval (@t) (e.faceAt p) a v) :
    Eval (@t) (e.faceAt q) a (v.pull (narrow e h)) := by
  have b : BaseMap (B.add p) (B.add q) Point.var := by
    refine ⟨.id _,h.context,?_⟩
    intro r i
    rw [Tope.subst_id]
    cases i with
    | here => exact h
    | there j => exact bySlot h.context (.there j)
  have g : Goes (e.faceAt p) (e.faceAt q) Point.var (narrow e h) := ⟨b,rfl⟩
  have r := substitution (@t) (σ := Tm.var) x g (fun i => .var _ i)
  rw [Tm.ps_id,Tm.sub_id] at r
  exact r

variable {l : (T.pull (inc e.pts p)).Value} {r : (T.pull (inc e.pts q)).Value}
  {k : (T.pull (inc e.pts (.conj p q))).Value}
  (d : Holds B (.disj p q)) (ja : HasType D Γ a A) (jb : HasType D Γ b A)
  (x : Eval (@t) (e.faceAt p) a ((T.pull (inc e.pts p)).elem l))
  (y : Eval (@t) (e.faceAt q) b ((T.pull (inc e.pts q)).elem r))
  (u : Eval (@t) (e.faceAt (.conj p q)) a ((T.pull (inc e.pts (.conj p q))).elem k))
  (v : Eval (@t) (e.faceAt (.conj p q)) b ((T.pull (inc e.pts (.conj p q))).elem k))

def branches : Branches e.pts p q T.d.p T.name where
  cover := d
  left := l
  right := r
  agree := by
    have wf := d.context.cons (overlapForm (B := B) d)
    have hp : Holds (B.add (.conj p q)) p :=
      ⟨wf,.left (.hyp .here (overlapForm (B := B) d))⟩
    have hq : Holds (B.add (.conj p q)) q :=
      ⟨wf,.right (.hyp .here (overlapForm (B := B) d))⟩
    have a₀ : k = l.pull (narrow e hp) := u.values (restrict hp x) wf ja
    have b₀ : k = r.pull (narrow e hq) := v.values (restrict hq y) wf jb
    intro i j z hl hr
    exact Hom.at (congrArg Sec.map (a₀.symm.trans b₀)) ⟨z,hl,hr⟩

include d ja jb x y u v in
theorem intro : ∃ z : T.Value, Eval (@t) e (.glue p q a b) (T.elem z) :=
  ⟨_,Eval.glue (T := T) (branches d ja jb x y u v) x y⟩

include d ja jb x y u v in
/-- Both pairs of expressions use the same two sections. One overlap
derivation already proves their geometric compatibility. -/
theorem glueEq
    (x' : Eval (@t) (e.faceAt p) a' ((T.pull (inc e.pts p)).elem l))
    (y' : Eval (@t) (e.faceAt q) b' ((T.pull (inc e.pts q)).elem r)) :
    ∃ z : T.Value, Eval (@t) e (.glue p q a b) (T.elem z) ∧
      Eval (@t) e (.glue p q a' b') (T.elem z) :=
  let c := branches d ja jb x y u v
  ⟨_,Eval.glue (T := T) c x y,Eval.glue (T := T) c x' y'⟩

section Computation
variable {z : Elem X}

theorem betaL (h : Holds B p) (w : Eval (@t) e (.glue p q a b) z) : Eval (@t) e a z :=
  w.step (substitution (@t)) h.context (.left h)

theorem betaR (h : Holds B q) (w : Eval (@t) e (.glue p q a b) z) : Eval (@t) e b z :=
  w.step (substitution (@t)) h.context (.right h)

include d in
theorem eta (w : Eval (@t) e a z) : Eval (@t) e (.glue p q a a) z := by
  let s : z.type.Value := ⟨z.point,rfl⟩
  let c : Branches e.pts p q z.d.p z.type.name :=
    ⟨d,s.pull (inc e.pts p),s.pull (inc e.pts q),fun _ _ _ => rfl⟩
  change Eval (@t) e (.glue p q a a) (z.type.elem s)
  rw [c.unique s rfl rfl]
  exact Eval.glue (T := z.type) c (w.facePull (substitution (@t)) d.context (leftForm d))
    (w.facePull (substitution (@t)) d.context (rightForm d))

end Computation
end
end RSTT.Simplicial.Split.Open.Glue
