import Foundation.RSTT.Ordinary.Derived.Extension.Common
import Foundation.RSTT.Shape.Transport

/-!
# Two presentations of a rectangle

Changing the outer binder leaves the product cube and its faces in
their original order. Product computation uses equality topes.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J}

/-- Extend a point substitution by a member of a shape. -/
def BaseMap.assign {U : Base T k} {ρ : PSub S n k} {s : Point S k}
    (h : BaseMap B U ρ) (t : Typed U.cube s I) (p : Holds U (ψ.atPoint s)) :
    BaseMap (B.over ψ) U (Fin.cases s ρ) := by
  have h' := (h.over ψ).comp (.member t p)
  have e : PSub.comp (PSub.lift ρ) (.single s) = Fin.cases s ρ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Point.weaken_single _ _
  rw [e] at h'
  exact h'

inductive ProductOrder : Cube S → Cube S → Cube S → Type where
  | direct {U V : Cube S} : ProductOrder U V (.prod U V)
  | reverse {U V : Cube S} : ProductOrder U V (.prod V U)

namespace ProductOrder

variable (o : ProductOrder I J K)

def rect (ψ : Shape I) (ζ : Shape J) : Shape K :=
  match o with
  | .direct => ψ.product ζ
  | .reverse => ζ.product ψ

def pack (x y : Point S n) : Point S n :=
  match o with
  | .direct => .pair x y
  | .reverse => .pair y x

def outer (z : Point S n) : Point S n :=
  match o with
  | .direct => z.fst
  | .reverse => z.snd

def inner (z : Point S n) : Point S n :=
  match o with
  | .direct => z.snd
  | .reverse => z.fst

variable {x y z : Point S n} {Ξ : CubeCtx S n}

theorem typed (hx : Typed Ξ x I) (hy : Typed Ξ y J) :
    Typed Ξ (o.pack x y) K := by
  cases o
  · exact .pair hx hy
  · exact .pair hy hx

theorem fst (hz : Typed Ξ z K) : Typed Ξ (o.outer z) I := by
  cases o
  · exact .fst hz
  · exact .snd hz

theorem snd (hz : Typed Ξ z K) : Typed Ξ (o.inner z) J := by
  cases o
  · exact .snd hz
  · exact .fst hz

def beta₁ (w : WF B.cube B.faces) (hx : Typed B.cube x I) (hy : Typed B.cube y J) :
    Holds B (.eq (o.outer (o.pack x y)) x) := by
  cases o
  · exact ⟨w, .betaFst hx hy⟩
  · exact ⟨w, .betaSnd hy hx⟩

def beta₂ (w : WF B.cube B.faces) (hx : Typed B.cube x I) (hy : Typed B.cube y J) :
    Holds B (.eq (o.inner (o.pack x y)) y) := by
  cases o
  · exact ⟨w, .betaSnd hx hy⟩
  · exact ⟨w, .betaFst hy hx⟩

def eta (w : WF B.cube B.faces) (hz : Typed B.cube z K) :
    Holds B (.eq z (o.pack (o.outer z) (o.inner z))) := by
  cases o <;> exact ⟨w, .eta hz⟩

theorem productAt (ψ : Shape I) (ζ : Shape J) (p : Point S n) :
    (ψ.product ζ).atPoint p = .conj (ψ.atPoint p.fst) (ζ.atPoint p.snd) := by
  change Tope.conj ((ψ.atPoint (.fst (.var (0 : Fin 1)))).subst (fun _ => p))
    ((ζ.atPoint (.snd (.var (0 : Fin 1)))).subst (fun _ => p)) = _
  rw [Shape.atPoint_subst, Shape.atPoint_subst]
  rfl

def projections (p : Holds B ((o.rect ψ ζ).atPoint z)) :
    Holds B (ψ.atPoint (o.outer z)) × Holds B (ζ.atPoint (o.inner z)) := by
  cases o <;> rw [rect, productAt] at p
  · exact ⟨⟨p.context, p.proof.left⟩, ⟨p.context, p.proof.right⟩⟩
  · exact ⟨⟨p.context, p.proof.right⟩, ⟨p.context, p.proof.left⟩⟩

def member (hx : Typed B.cube x I) (hy : Typed B.cube y J)
    (u : Holds B (ψ.atPoint x)) (v : Holds B (ζ.atPoint y)) :
    Holds B ((o.rect ψ ζ).atPoint (o.pack x y)) := by
  have l := ψ.transport hx (o.beta₁ (B := B) u.context hx hy).proof.symm u.proof
  have r := ζ.transport hy (o.beta₂ (B := B) v.context hx hy).proof.symm v.proof
  cases o <;> rw [rect, productAt]
  · exact ⟨u.context, .conj l r⟩
  · exact ⟨u.context, .conj r l⟩

/-- Two fresh points, with the inner one at index zero. -/
def pairSub : PSub S (n+1) (n+2) :=
  Fin.cases (o.pack (.var 1) (.var 0)) (PSub.comp .weaken .weaken)

def projSub : PSub S (n+2) (n+1) :=
  Fin.cases (o.inner (.var 0)) (Fin.cases (o.outer (.var 0)) PSub.weaken)

def pairMap (w : WF B.cube B.faces) (ψ : Shape I) (ζ : Shape J) :
    BaseMap (B.over (o.rect ψ ζ)) ((B.over ψ).over ζ) o.pairSub := by
  let a := BaseMap.enter (B := B) w ψ
  let b := BaseMap.enter (B := B.over ψ) a.wf ζ
  exact (a.comp b).assign (o.typed (.var 1) (.var 0))
    (o.member (.var 1) (.var 0) (b.holdsAt (genericMember w ψ)) (genericMember a.wf ζ))

def projMap (w : WF B.cube B.faces) (ψ : Shape I) (ζ : Shape J) :
    BaseMap ((B.over ψ).over ζ) (B.over (o.rect ψ ζ)) o.projSub :=
  let a := BaseMap.enter (B := B) w (o.rect ψ ζ)
  let p := o.projections (genericMember (B := B) w (o.rect ψ ζ))
  (a.assign (o.fst (.var 0)) p.1).assign (o.snd (.var 0)) p.2

end ProductOrder
end RSTT.Ordinary
