import MRsk

/-!
Live-file check. This program does not compile any input. It also runs
negative controls against fresh proposals, separately from stale replay.
-/
open MRsk MRsk.Pinned

private def requireTest (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"failed: {label}"

private def accepts (input : Bytes) : Bool :=
  match generate input with
  | some data => replay input data
  | none => false

private def mutations (s h i : String) : List (String × Bytes) :=
  let atS := fun t : String => Bytes.mk t.toUTF8 h.toUTF8 i.toUTF8
  let atH := fun t : String => Bytes.mk s.toUTF8 t.toUTF8 i.toUTF8
  let atI := fun t : String => Bytes.mk s.toUTF8 h.toUTF8 t.toUTF8
  [
    ("shape body", atS (s.replace "TOP\n" "BOT\n")),
    ("wrong shape reference", atH (h.replace "Δ¹" "Δ²")),
    ("swapped ends", atH ((h.replace "↦ x" "↦ y").replace "↦ y]" "↦ x]")),
    ("duplicate face", atH (h.replace "1₂" "0₂")),
    ("wrong point", atH (h.replace "t ≡ 1₂" "u ≡ 1₂")),
    ("interval claimed covered by ends", atS (s.replace "→ TOP" "→ (t ≡ 0₂ ∨ t ≡ 1₂)")),
    ("unbound endpoint", atH (h.replace "↦ x" "↦ z")),
    ("duplicate binder", atH (h.replace "x y" "x x")),
    ("wrong codomain", atH (h.replace "→ A" "→ B")),
    ("wrong binder type", atI (i.replace "x : A" "x : B")),
    ("unresolved dependency", atI (i.replace ": hom" ": hom2")),
    ("wrong type argument", atI (i.replace "hom A" "hom x")),
    ("different target", atI (i.replace "x x" "x y")),
    ("extra free variable", atI ((i.replace "( x :" "( x y :").replace "x x" "x y")),
    ("point shadows variable", atI (i.replace "\\ t" "\\ x")),
    ("point as term", atI (i.replace "→ x" "→ t")),
    ("wrong public name", atI (i.replace "id-hom" "other")),
    ("free loop", atI (i.replace "\\ t → x" "f")),
    ("hole", atI (i.replace "→ x" "→ ?")),
    ("postulate", atI ("#postulate f (A : U) : A\n" ++ i)),
    ("universe level", atI (i.replace "A : U" "A : U 1")),
    ("universe cycle", atI (i.replace "A : U" "U : U")),
    ("unconsumed suffix", atI (i ++ "#def more")),
    ("invalid UTF-8", ⟨s.toUTF8, h.toUTF8, i.toUTF8.push 255⟩)
  ]

def main (args : List String) : IO Unit := do
  let dir : System.FilePath ← match args with
    | [] => pure "Fixtures"
    | [path] => pure path
    | _ => throw <| IO.userError "expected a directory containing the three excerpts"
  let b : Bytes := ⟨← IO.FS.readBinFile (dir / "interval.rzk"),
    ← IO.FS.readBinFile (dir / "hom.rzk"), ← IO.FS.readBinFile (dir / "id-hom.rzk")⟩
  requireTest "stale artifact or changed files" (replay b artifact)
  requireTest "fresh generation" (accepts b)
  requireTest "forged proposal" (!replay b { artifact with program := ⟨0,1,0⟩ })
  let s := String.ofList source.shape
  let h := String.ofList source.hom
  let i := String.ofList source.identity
  let cases := mutations s h i
  for (label, input) in cases do
    requireTest label (!accepts input && !replay input artifact)
  let edited := { b with hom := (h.replace "exactly" "precisely").toUTF8 }
  requireTest "fresh comment edit" (accepts edited)
  requireTest "stale dependency" (!replay edited artifact)
  IO.println s!"Verified {b.shape.size + b.hom.size + b.identity.size} bytes. Δ¹ → hom → id-hom"
  IO.println "External type A, term x : A. No postulates. Endpoints x,y. Body x."
  IO.println s!"Rejected {cases.length} mutations, a forged proposal and a stale dependency."
