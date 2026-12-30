import FlatParameters.Sketch

/-! Bounded inference for the ordinary fragment and open flat parameters.
Failed proof search does not assert the absence of a derivation. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def firstOrder (f : Engine) (g : Scope) (x : Code) (o : Unary) : Answer g (.one o x) :=
  match o with
  | .fst => do
    let some ⟨.bind .sigma _ _,h⟩ := f g x | none
    return ⟨_,.fst h⟩
  | .snd => do
    let some ⟨.bind .sigma _ _,h⟩ := f g x | none
    return ⟨_,.snd h⟩
  | .refl => do
    let some ⟨_,h⟩ := f g x | none
    return ⟨_,.refl h⟩
  | .eta => do
    let some ⟨.bind .pi _ _,h⟩ := f g x | none
    return ⟨_,.piEta h⟩
  | .flat => do
    let some ⟨_,h⟩ := levelOf f (g.lock .flat) x | none
    return ⟨_,.flat h⟩
  | .introFlat => do
    let some ⟨_,h⟩ := f (g.lock .flat) x | none
    return ⟨_,.introFlat h⟩
  | .out => do
    let some ⟨.one .flat _,h⟩ := f g x | none
    return ⟨_,.out h⟩
  | .repr => do
    let some ⟨_,h⟩ := levelOf f (g.lock .flat) x | none
    return ⟨_,.reprT h⟩
  | .eps => do
    let some ⟨_,h⟩ := levelOf f (g.lock .flat) x | none
    return ⟨_,.eps h⟩
  | _ => none

def secondOrder (f : Engine) (g : Scope) (x y : Code) (o : Binary) : Answer g (.two o x y) :=
  match o with
  | .app => do
    let some v := f g x | none
    match v with
    | ⟨.bind .pi a _,h⟩ => do
      let some ⟨k⟩ := check f g y a | none
      return ⟨_,.app h k⟩
    | ⟨t,h⟩ => do
      let ⟨.bind .pi a d,p⟩ := reduce 60 t | none
      let some ⟨_,r⟩ := sortOf f g (.bind .pi a d) | none
      let some ⟨k⟩ := check f g y a | none
      return ⟨_,.app (h.conv r p) k⟩
  | .ap => do
    let some ⟨.bind .pi a b,h⟩ := f g x | none
    let c := Expr.subst 0 (.basic .star) b
    if e : b = c.wk 0 then
      let some ⟨.two .ident l r,k⟩ := f g y | none
      let some ⟨i⟩ := check f g (embed l) a | none
      let some ⟨j⟩ := check f g (embed r) a | none
      return ⟨_,.ap (b := c) (show Every _ _ (.bind .pi a (c.wk 0)) from e ▸ h)
        (by rw [raw_embed] at i; exact i) (by rw [raw_embed] at j; exact j) k⟩
    else none
  | .ident => do
    let some ⟨a,h⟩ := f g x | none
    let some ⟨k⟩ := check f g y a | none
    let some ⟨_,m⟩ := sortOf f g a | none
    return ⟨_,.ident m h k⟩
  | .ind i => do
    let some ⟨_,h⟩ := levelOf f g x | none
    let some ⟨k⟩ := check f g y x.raw | none
    return ⟨_,.ind i h k⟩
  | .ua => do
    let some ⟨i,h⟩ := levelOf f g x | none
    let some ⟨k⟩ := check f g y (.univ i) | none
    return ⟨_,Every.univalence h k⟩
  | .tiny => do
    let some ⟨_,h⟩ := levelOf f (g.lock .flat) x | none
    let some ⟨_,k⟩ := levelOf f (g.lock .flat) y | none
    return ⟨_,.tiny h k⟩
  | _ => none

def step (f : Engine) (s : Scope) (t : Code) : Answer s t :=
  match t with
  | .var i =>
    match e : lookup s.env.types i, s.access i .plain with
    | some a, isTrue u => some ⟨a,.var ⟨e,u⟩⟩
    | _,_ => none
  | .univ i => some ⟨_,.typeU i⟩
  | .basic _ => none
  | .one o x => firstOrder f s x o
  | .two o x y => secondOrder f s x y o
  | .bind b a t =>
    match b with
    | .letFlat => none
    | .pi => do
      let some ⟨_,h⟩ := levelOf f s a | none
      let some ⟨_,k⟩ := levelOf f (s.bind a.raw) t | none
      return ⟨_,.pi h k⟩
    | .sigma => do
      let some ⟨_,h⟩ := levelOf f s a | none
      let some ⟨_,k⟩ := levelOf f (s.bind a.raw) t | none
      return ⟨_,.sigma h k⟩
    | .lam => do
      let some ⟨_,h⟩ := levelOf f s a | none
      let some ⟨_,k⟩ := f (s.bind a.raw) t | none
      return ⟨_,.lam h k⟩
  | .pack z x y =>
    match z with
    | .bind .sigma a b => do
      let some ⟨_,h⟩ := levelOf f s (.bind .sigma a b) | none
      let some ⟨i⟩ := check f s x a.raw | none
      let some ⟨j⟩ := check f s y (Expr.subst 0 x.raw b.raw) | none
      return ⟨_,.pack h i j⟩
    | _ => none
  | .casesOnPair x m d => do
    let some ⟨.bind .sigma a b,h⟩ := f s x | none
    let some ⟨.bind .pi u (.univ j),k⟩ := f s m | none
    if e : u = .bind .sigma a b then
      let some ⟨r⟩ := check f s d (splitType a b m.raw) | none
      return ⟨_,.split h (show Every _ _ (Expr.fn (.bind .sigma a b) (.univ j)) from e ▸ k) r⟩
    else none
  | .pathMapAt i a b => do
    let some ⟨h⟩ := check f s a (.univ i) | none
    let some ⟨k⟩ := check f s b (.univ i) | none
    return ⟨_,Every.typed h k⟩
  | .asType x a => do
    let some ⟨b,k⟩ := f s x | none
    let some ⟨_,h⟩ := levelOf f s a | none
    let some ⟨p⟩ := conversion b a.raw | none
    return ⟨_,k.conv h p⟩

def search : Nat → Engine
| 0 => fun _ _ => none
| n+1 => step (search n)

theorem certified {g t a} (n : Nat) (h : (check (search n) g t a).isSome) :
    Every g.env t.raw a := ((check (search n) g t a).get h).down

end RSTT.FlatParameters.Derivation
