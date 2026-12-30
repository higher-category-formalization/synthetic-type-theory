# mRsk — the identity excerpt

This Lean 4.36.0 package checks three complete Rzk declaration excerpts
under a single external type parameter. Run `./verify.sh` from this
directory. Only Lean, its bundled libraries, and Foundation are needed.

## Input contract

The UTF-8 files in [Fixtures](Fixtures/) quote the following lines of
[rzk-lang/sHoTT at f3176d9](https://github.com/rzk-lang/sHoTT/tree/f3176d918c293faa42efbdda729963aba05bbf7e).
The language profile is fixed to the displayed fragment of `rzk-1`.
Each file starts at `#def` and ends in LF, without Markdown fences.

| Excerpt | Source | Bytes | Dependencies and reading |
| --- | --- | ---: | --- |
| [interval.rzk](Fixtures/interval.rzk) | [02, lines 16–18](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L16-L18) | 42 | Δ¹ is the entire interval, with point binder t. |
| [hom.rzk](Fixtures/hom.rzk) | [05, lines 44–51](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/05-segal-types.rzk.md#L44-L51) | 186 | Uses Δ¹. The two branches name independent x,y of type A. |
| [id-hom.rzk](Fixtures/id-hom.rzk) | [05, lines 706–710](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/05-segal-types.rzk.md#L706-L710) | 63 | Uses hom with y := x. The body names x under a fresh point binder. |

The reader accepts the exact token patterns in [Parser](MRsk/Parser.lean).
Names begin with an ASCII or Greek letter and can continue with such letters,
digits, a hyphen or ¹. Reserved names are excluded. Spaces, tabs, LF, CR
and line comments starting at a token boundary are handled by the scanner.
Public names and dependency order are fixed. Local names may change
consistently. Shadowing, holes, postulates, extra arguments, level syntax,
unsupported expressions and trailing tokens are rejected.

`A : U` supplies one nullary type symbol. The result annotation `: U` on
hom specifies type formation. The only ordinary input to id-hom is x : A.
The language carries no extra postulates. No claim is made about quantifying
over an internal universe, checking the surrounding files in their project
scope, or reproducing the behavior of a particular Rzk executable.

## Evidence

* [Checker](MRsk/Checker.lean) builds RSTT derivations. `check_sound`
  returns the context, hom formation, the two generic endpoint equations,
  diagonal substitution, typing and a judgmental comparison. `leftGuard`
  uses symmetry of the tope equation. `Checked.beta` works at an arbitrary
  typed interval point after base change.
* [Elaboration](MRsk/Elaboration.lean) separates token grammar from scope
  and de Bruijn lookup. `elaborate_sound` and `Elaborates.elaborate_eq`
  give both directions for this grammar.
* [Replay](MRsk/Replay.lean) accepts the current bytes separately from the
  proposed data. `replay_spec` characterizes acceptance by the exact bytes,
  a grammatical reading, and the ordered contract. `replay_sound` supplies
  a `Verified` value. `Verified.generated` and `Verified.unique` identify
  the only possible accepted proposal. `reject_stale` also covers edits to
  ignored comments.
* [Pinned](MRsk/Pinned.lean) stores character lists to make kernel reduction
  practical. `Pinned.generated` checks the actual computation by reflexivity.
  `Pinned.proposed` includes UTF-8 decoding. `Pinned.verified` is the public
  certificate. The kernel statement is about these embedded inputs.
* [CheckFiles](CheckFiles.lean) reads the current files in binary mode and
  checks them against that certificate. Reading files and selecting the
  upstream lines remain external steps. To check another copy, run
  `lake env lean --run CheckFiles.lean path/to/directory` after building.
  The directory must have the three file names in the table.
* [Independent](Tests/Independent.lean) tests the open contexts x,y and x,f.
  A free loop f has both expected endpoints and a different raw body.
  Assigning the constant x to hom A x y would require an additional
  judgmental equality x ≡ y. These are syntactic tests. They establish
  no general non-derivability result. [Source](Tests/Source.lean) checks
  fresh renamings, swapped endpoints and forged resolution by kernel proofs.
* [Checks](Checks.lean) verifies the type slot and context, audits all local
  declarations for transitive axioms, and checks proof dependencies.
  `verify.sh` also runs each substantive module through Lean's
  `leanchecker` separately, starting from its imports. This avoids a crash
  observed with a single concurrent package replay on this toolchain.
