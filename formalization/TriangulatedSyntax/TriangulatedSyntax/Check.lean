import TriangulatedSyntax.Judgment
/-! Proof-producing inference. Failure or exhaustion of the recursion
bound gives no judgment. Successful inference returns a derivation. -/
namespace RSTT.TT
abbrev Result (g : Context) (t : Expr) := Option { a : Expr // Has g t a }
abbrev Infer := (g : Context) → (t : Expr) → Result g t

def check (f : Infer) (g : Context) (t a : Expr) : Option (PLift (Has g t a)) := do
  let some ⟨b,h⟩ := f g t | none
  if e : b = a then some ⟨e ▸ h⟩ else none

def level (f : Infer) (g : Context) (t : Expr) :
    Option { i : Nat // Has g t (.univ i) } := do
  let some ⟨.univ i, h⟩ := f g t | none
  return ⟨i,h⟩

def nondep (f : Infer) (g : Context) (t : Expr) :
    Option { ab : Expr × Expr // Has g t (Expr.fn ab.1 ab.2) } := do
  let some ⟨.bind .pi a b,h⟩ := f g t | none
  let c := Expr.subst 0 (.basic .star) b
  if e : b = c.wk 0 then return ⟨(a,c), show Has g t (.bind .pi a (c.wk 0)) from e ▸ h⟩
  else none

def inferOne (f : Infer) (g : Context) (x : Expr) (o : Unary) : Result g (.one o x) :=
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
  | .eta => none
  | .trunc => do
    let some ⟨_,h⟩ := level f g x | none
    return ⟨_,.trunc h⟩
  | .flat => do
    let some ⟨_,h⟩ := level f [] x | none
    return ⟨_,.flat h⟩
  | .introFlat => do
    let some ⟨_,h⟩ := f [] x | none
    return ⟨_,.introFlat h⟩
  | .out => do
    let some ⟨.one .flat _,h⟩ := f g x | none
    return ⟨_,.out h⟩
  | .mapFlat => do
    let some ⟨_,h⟩ := nondep f [] x | none
    return ⟨_,.mapFlat h⟩
  | .repr => do
    let some ⟨_,h⟩ := level f [] x | none
    return ⟨_,.reprT h⟩
  | .eps => do
    let some ⟨_,h⟩ := level f [] x | none
    return ⟨_,.eps h⟩

def inferTwo (f : Infer) (g : Context) (x y : Expr) (o : Binary) : Result g (.two o x y) :=
  match o with
  | .app => do
    let some ⟨.bind .pi a _,h⟩ := f g x | none
    let some ⟨k⟩ := check f g y a | none
    return ⟨_,.app h k⟩
  | .ap => do
    let some ⟨(a,_),h⟩ := nondep f g x | none
    let some ⟨.two .ident l r,k⟩ := f g y | none
    let some ⟨i⟩ := check f g l a | none
    let some ⟨j⟩ := check f g r a | none
    return ⟨_,.ap h i j k⟩
  | .ident => do
    let some ⟨a,h⟩ := f g x | none
    let some ⟨k⟩ := check f g y a | none
    let some ⟨_,m⟩ := level f g a | none
    return ⟨_,.ident m h k⟩
  | .ind _ | .flatId | .ua | .split => none
  | .tiny => do
    let some ⟨_,h⟩ := level f [] x | none
    let some ⟨_,k⟩ := level f [] y | none
    return ⟨_,.tiny h k⟩
  | .sum => do
    let some ⟨_,h⟩ := level f g x | none
    let some ⟨_,k⟩ := level f g y | none
    return ⟨_,.sum h k⟩
  | .pushout => do
    let some ⟨(a,b),s⟩ := nondep f g x | none
    let some ⟨(_,c),_⟩ := nondep f g y | none
    let some ⟨t⟩ := check f g y (Expr.fn a c) | none
    let some ⟨_,i⟩ := level f g a | none
    let some ⟨_,j⟩ := level f g b | none
    let some ⟨_,k⟩ := level f g c | none
    return ⟨_,.pushout i j k s t⟩
  | .left => do
    let some ⟨(a,_),s⟩ := nondep f g x | none
    let some ⟨(_,c),_⟩ := nondep f g y | none
    let some ⟨t⟩ := check f g y (Expr.fn a c) | none
    let some ⟨_,h⟩ := level f g (.two .pushout x y) | none
    return ⟨_,.left h s t⟩
  | .right => do
    let some ⟨(a,_),s⟩ := nondep f g x | none
    let some ⟨(_,c),_⟩ := nondep f g y | none
    let some ⟨t⟩ := check f g y (Expr.fn a c) | none
    let some ⟨_,h⟩ := level f g (.two .pushout x y) | none
    return ⟨_,.right h s t⟩

def checkBeta (f : Infer) (g : Context) (t a : Expr) : Option (PLift (Has g t a)) :=
  match a with
  | .two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w) => do
    let some ⟨_,h⟩ := level f g (.two .ident (.two .app (.bind .lam l x) z)
      (.two .app (.bind .lam r y) w)) | none
    let some ⟨k⟩ := check f g t (.two .ident (Expr.subst 0 z x) (Expr.subst 0 w y)) | none
    return ⟨.expand h k⟩
  | _ => none

def inferStep (f : Infer) (g : Context) (t : Expr) : Result g t :=
  match t with
  | .var i =>
    match e : lookup g i with
    | some a => some ⟨a,.var e⟩
    | none => none
  | .univ i => some ⟨_,.typeU i⟩
  | .basic c => if e : c.early then some ⟨_,.basic c e⟩ else none
  | .one o x => inferOne f g x o
  | .two o x y => inferTwo f g x y o
  | .bind b a t =>
    match b with
    | .letFlat => none
    | .pi => do
      let some ⟨_,h⟩ := level f g a | none
      let some ⟨_,k⟩ := level f (a::g) t | none
      return ⟨_,.pi h k⟩
    | .sigma => do
      let some ⟨_,h⟩ := level f g a | none
      let some ⟨_,k⟩ := level f (a::g) t | none
      return ⟨_,.sigma h k⟩
    | .lam => do
      let some ⟨_,h⟩ := level f g a | none
      let some ⟨_,k⟩ := f (a::g) t | none
      return ⟨_,.lam h k⟩
  | .pack s x y =>
    match s with
    | .bind .sigma a b => do
      let some ⟨_,h⟩ := level f g (.bind .sigma a b) | none
      let some ⟨i⟩ := check f g x a | none
      let some ⟨j⟩ := check f g y (Expr.subst 0 x b) <|> checkBeta f g y (Expr.subst 0 x b) | none
      return ⟨_,.pack h i j⟩
    | _ => none

def derive : Nat → Infer
| 0 => fun _ _ => none
| n+1 => inferStep (derive n)

theorem checked {g t a} (n : Nat) (h : (check (derive n) g t a).isSome) : Has g t a :=
  ((check (derive n) g t a).get h).down

open Form
example : Has [] (pow I 0) (.univ 0) := checked 10 rfl
example : Has [] (ax8 I I 0) (.univ 0) := checked 60 rfl
example : Has [] (binary .tiny I I 0) (ax8 I I 0) := checked 10 rfl
example : (derive 10 [.univ 0] (.one .repr (.var 0))).isSome = false := rfl
end RSTT.TT
