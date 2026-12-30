import Init

/-!
The surface language for three sHoTT declarations in dependency order.
Each input is one complete excerpt, without Markdown fences. All names,
including occurrences in annotations and guards, survive parsing. Name
resolution and the use of `U` as a schematic parameter are separate checks.
-/

namespace MRsk

structure ShapeSyntax where
  name : String
  point : String
  deriving Repr, DecidableEq

structure HomSyntax where
  name : String
  typeParam : String
  leftParam : String
  rightParam : String
  paramType : String
  point : String
  shape : String
  codomain : String
  leftPoint : String
  leftValue : String
  rightPoint : String
  rightValue : String
  deriving Repr, DecidableEq

structure IdSyntax where
  name : String
  typeParam : String
  param : String
  paramType : String
  hom : String
  typeArg : String
  leftArg : String
  rightArg : String
  point : String
  body : String
  deriving Repr, DecidableEq

structure ProgramSyntax where
  shape : ShapeSyntax
  hom : HomSyntax
  identity : IdSyntax
  deriving Repr, DecidableEq

inductive Token where
  | fixed (text : String)
  | ident (text : String)
  deriving Repr, DecidableEq

namespace Token

private def letter (c : Char) : Bool :=
  c.isAlpha || ('Α' ≤ c && c ≤ 'Ρ') || ('Σ' ≤ c && c ≤ 'Ω') ||
    ('α' ≤ c && c ≤ 'ω')

/-- Restricted alphabet for this profile, including the superscript in Δ¹.
Keep keywords out of all identifier positions. -/
private def reserved : List String :=
  ["BOT", "CUBE", "II", "Sigma", "TOP", "TOPE", "U", "Unit", "as",
   "compute", "eliminate", "first", "idJ", "in", "inf", "into", "let",
   "match", "mod", "recBOT", "recOR", "refl", "rzk-1", "second", "sup",
   "unit", "uses", "with", "Σ"]

private def classify (cs : List Char) : Token :=
  let s := String.ofList cs
  match cs with
  | c :: rest =>
    if letter c && rest.all (fun d => letter d || d.isDigit || d == '¹' || d == '-') &&
        !reserved.contains s then .ident s
    else .fixed s
  | [] => .fixed ""

private def name? : Token → Option String
  | .ident s => some s
  | .fixed _ => none

end Token

private def emit (rev : List Char) (tail : List Token) : List Token :=
  match rev with
  | [] => tail
  | _ => Token.classify rev.reverse :: tail

/-- A line comment starts at a token boundary. Operators such as ≡ and →
are words, so an unseparated `t≡0₂` cannot silently become three tokens.
Only whitespace and comments are discarded. -/
private def scan (rev : List Char) (comment : Bool) : List Char → List Token
  | [] => emit rev []
  | c :: cs =>
    if c == '\n' || c == '\r' then emit rev (scan [] false cs)
    else if comment then scan [] true cs
    else if c == ' ' || c == '\t' then emit rev (scan [] false cs)
    else if c == '-' && rev.isEmpty && cs.head? == some '-' then scan [] true cs
    else if c == '(' || c == ')' || c == '[' || c == ']' || c == ',' || c == '\\' then
      emit rev (.fixed (String.singleton c) :: scan [] false cs)
    else scan (c :: rev) false cs

def lex (s : String) : List Token := scan [] false s.toList

open Token in
def ShapeSyntax.tokens (s : ShapeSyntax) : List Token :=
  [fixed "#def", ident s.name, fixed ":", fixed "2", fixed "→", fixed "TOPE",
   fixed ":=", fixed "\\", ident s.point, fixed "→", fixed "TOP"]

open Token in
def HomSyntax.tokens (h : HomSyntax) : List Token :=
  [fixed "#def", ident h.name,
   fixed "(", ident h.typeParam, fixed ":", fixed "U", fixed ")",
   fixed "(", ident h.leftParam, ident h.rightParam, fixed ":", ident h.paramType, fixed ")",
   fixed ":", fixed "U", fixed ":=",
   fixed "(", ident h.point, fixed ":", ident h.shape, fixed ")", fixed "→", ident h.codomain,
   fixed "[", ident h.leftPoint, fixed "≡", fixed "0₂", fixed "↦", ident h.leftValue,
   fixed ",", ident h.rightPoint, fixed "≡", fixed "1₂", fixed "↦", ident h.rightValue, fixed "]"]

open Token in
def IdSyntax.tokens (i : IdSyntax) : List Token :=
  [fixed "#def", ident i.name,
   fixed "(", ident i.typeParam, fixed ":", fixed "U", fixed ")",
   fixed "(", ident i.param, fixed ":", ident i.paramType, fixed ")",
   fixed ":", ident i.hom, ident i.typeArg, ident i.leftArg, ident i.rightArg,
   fixed ":=", fixed "\\", ident i.point, fixed "→", ident i.body]

/-- Exact token grammar. No declaration can have an unconsumed suffix. -/
structure Parsed (shape hom identity : String) (p : ProgramSyntax) : Prop where
  shape_tokens : lex shape = p.shape.tokens
  hom_tokens : lex hom = p.hom.tokens
  identity_tokens : lex identity = p.identity.tokens

private def shapeNames : List String → Option ShapeSyntax
  | [n, t] => some ⟨n, t⟩
  | _ => none

private def homNames : List String → Option HomSyntax
  | [n, a, x, y, b, t, s, c, l, u, r, v] => some ⟨n, a, x, y, b, t, s, c, l, u, r, v⟩
  | _ => none

private def idNames : List String → Option IdSyntax
  | [n, a, x, b, h, c, l, r, t, v] => some ⟨n, a, x, b, h, c, l, r, t, v⟩
  | _ => none

/-- Guess a syntax tree from the names, then check its complete spelling.
This separates the search for slots from the definition of the grammar. -/
private def readDecl {α : Type} (names : List String → Option α)
    (spell : α → List Token) (ts : List Token) : Option α := do
  let tree ← names (ts.filterMap Token.name?)
  if ts = spell tree then some tree else none

private theorem readDecl_sound {α : Type} {names : List String → Option α}
    {spell : α → List Token} {ts : List Token} {tree : α}
    (h : readDecl names spell ts = some tree) : ts = spell tree := by
  unfold readDecl at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, _, he⟩ := h
  split at he
  · cases he
    assumption
  · contradiction

def parseTokens (s h i : List Token) : Option ProgramSyntax := do
  let shape ← readDecl shapeNames ShapeSyntax.tokens s
  let hom ← readDecl homNames HomSyntax.tokens h
  let identity ← readDecl idNames IdSyntax.tokens i
  return ⟨shape, hom, identity⟩

def parse (shape hom identity : String) : Option ProgramSyntax :=
  parseTokens (lex shape) (lex hom) (lex identity)

theorem parse_sound {shape hom identity : String} {p : ProgramSyntax}
    (h : parse shape hom identity = some p) : Parsed shape hom identity p := by
  unfold parse parseTokens at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨s, hs, d, hd, i, hi, rfl⟩ := h
  exact ⟨readDecl_sound hs, readDecl_sound hd, readDecl_sound hi⟩

def parseChars (s h i : List Char) : Option ProgramSyntax :=
  parseTokens (scan [] false s) (scan [] false h) (scan [] false i)

theorem parse_ofList (s h i : List Char) :
    parse (.ofList s) (.ofList h) (.ofList i) = parseChars s h i := by
  simp only [parse, lex, String.toList_ofList, parseChars]

theorem parseChars_sound {s h i : List Char} {p : ProgramSyntax}
    (e : parseChars s h i = some p) : Parsed (.ofList s) (.ofList h) (.ofList i) p :=
  parse_sound ((parse_ofList s h i).trans e)

private theorem readDecl_complete {α : Type} {names : List String → Option α}
    {spell : α → List Token} {tree : α}
    (h : names ((spell tree).filterMap Token.name?) = some tree) :
    readDecl names spell (spell tree) = some tree := by
  simp [readDecl, h]

/-- Conversely, every match of the three token grammars is accepted. -/
theorem Parsed.parse_eq {s h i : String} {p : ProgramSyntax} (e : Parsed s h i p) :
    parse s h i = some p := by
  rw [parse, e.shape_tokens, e.hom_tokens, e.identity_tokens]
  have hs : readDecl shapeNames ShapeSyntax.tokens p.shape.tokens = some p.shape :=
    readDecl_complete rfl
  have hh : readDecl homNames HomSyntax.tokens p.hom.tokens = some p.hom :=
    readDecl_complete rfl
  have hi : readDecl idNames IdSyntax.tokens p.identity.tokens = some p.identity :=
    readDecl_complete rfl
  rw [parseTokens, hs, hh, hi]
  rfl

theorem Parsed.unique {s h i : String} {p q : ProgramSyntax}
    (hp : Parsed s h i p) (hq : Parsed s h i q) : p = q :=
  Option.some.inj (hp.parse_eq.symm.trans hq.parse_eq)

end MRsk
