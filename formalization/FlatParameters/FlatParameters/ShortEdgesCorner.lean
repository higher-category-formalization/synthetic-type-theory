import FlatParameters.ShortEdgesTransport
import FlatParameters.ShortEdgesMerge

/-! Evaluate the two legs along the two short edges.
The third field computes their compatibility including the change
between the lower and upper order witnesses. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def atCorner := lam Seam.vertexType fun op => lam transportType fun tr =>
  cases lam fun d a f g p =>
  lam (d.agreement a f g p) fun w =>
  lam (d.triangles a) fun t => lam (d.allCones a f g (fst w) t) fun z =>
    let l := lam d.i fun i => app (fst (snd (three z i d.b (app d.v i)))) (refl d.b)
    let r := lam d.i fun j => app (fst (three z d.e j (app d.w j))) (refl d.e)
    let o := Horn.ord d.m d.b d.e
    let v := two t d.e d.b
    let i := app d.v d.e
    let j := app d.w d.b
    let y := lam o fun u => app (fst (three z d.e d.b u)) (refl d.e)
    let t₀ := app a d.e
    let h := two (snd (snd (three z d.e d.b i))) (refl d.e) (refl d.b)
    let m := six tr t₀ (app v i) (app f d.e) (app g d.b) (app y i) (app l d.e)
    let n := four m (four (fst w) d.e d.b (refl d.e) (refl d.b)) (d.reverse a f g p) (snd w) h
    let k := six (six op o t₀ v (app f d.e) (app g d.b) p) y i j d.compare (app l d.e) n
    pair (d.boundary a f g p t) l (pair (d.lastProof a f g p t l) r k)

def atCornerType := cases all fun d a f g p =>
  all (d.agreement a f g p) fun w =>
  all (d.triangles a) fun t => arr (d.allCones a f g (fst w) t) (d.boundary a f g p t)
def cornerArgs := arr Seam.vertexType (arr transportType atCornerType)
theorem atCornerChecked : Every .empty (atCorner 0) (cornerArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def cornerOp := two atCorner Seam.vertex transport
theorem cornerReady : Every .empty (cornerOp 0) (atCornerType 0) :=
  (atCornerChecked.app Seam.vertexReady).app transportReady

end RSTT.FlatParameters.Derivation.ShortEdges
