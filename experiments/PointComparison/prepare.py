"""Recreate the closed Lean experiments from pinned Git trees."""
from argparse import ArgumentParser
from io import BytesIO
from pathlib import Path
from subprocess import check_output
from zipfile import ZipFile

from evaluation import comparisons, extend

ROOT = Path(__file__).resolve().parent
DISPLAYED = "cb2ea566e07d6efc018171b0b6a212bf4ddd735b"
CURRENT = "b2d7e0cee35fdae14df8aa29e3b14c9d05276c53"
WITH_J = "b2029b9244b33d70974dd4f21cf9557aac1d6d16"


def snapshot(commit):
    data = check_output(["git", "archive", "--format=zip",
                         commit + ":formalization/Foundation", "Foundation"], cwd=ROOT.parents[1])
    with ZipFile(BytesIO(data)) as src:
        return {name: src.read(name).decode().replace("\r\n", "\n")
                for name in src.namelist() if name.endswith(".lean")}


def emit(name, body):
    path = ROOT / "generated" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text(encoding="utf-8") != body:
        path.write_text(body, encoding="utf-8", newline="\n")


def replace(s, before, after, count=1):
    if s.count(before) != count:
        raise ValueError(f"Expected {count} instances of {before!r}")
    return s.replace(before, after)


def restrict(name, s):
    """B keeps the ambient proof and additionally demands an empty-face proof.
    Only the second proof requires new work at each comparison site.
    """
    if name == "Derivation.lean":
        s = replace(s, "inductive Judgment", """structure Global (B : Base T n) (s t : Point S n)
    extends Sequent T B.cube B.faces (.eq s t) where
  absolute : Deriv T B.cube [] (.eq s t)

def Global.symm {B : Base T n} {s t : Point S n} (e : Global B s t) : Global B t s :=
  ⟨⟨e.context, e.proof.symm⟩, e.absolute.symm⟩

inductive Judgment""")
        return replace(s, "Holds B (.eq s t) → Derivation (B.over ψ)",
                       "Global B s t → Derivation (B.over ψ)")
    if name == "BaseChange.lean":
        s = replace(s, "end BaseMap", """def globalEq {s t : Point S n} (h : BaseMap B U ρ) (e : Global B s t) :
    Global U (s.subst ρ) (t.subst ρ) :=
  ⟨h.holds e.toSequent, e.absolute.subst h.typed⟩

end BaseMap""")
        return replace(s, "(hmap.holds e) (a.rebase (hmap.over _))",
                       "(hmap.globalEq e) (a.rebase (hmap.over _))")
    if name == "PointBinder.lean":
        s = replace(s, "Holds B (φ.atPoint t) → Holds B (.eq s t)",
                       "Holds B (φ.atPoint t) → Global B s t")
        return replace(s, "(h.holdsAt v) (h.holds e)", "(h.holdsAt v) (h.globalEq e)")
    if name == "Conversion.lean":
        return replace(s, "(v : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))",
                       "(v : Holds B (ψ.atPoint t)) (e : Global B s t)", 2)
    if name == "Derived/Extension/ProductOrder.lean":
        for a, b in [("(o.outer (o.pack x y))", "x"), ("(o.inner (o.pack x y))", "y"),
                     ("z", "(o.pack (o.outer z) (o.inner z))")]:
            s = replace(s, f"Holds B (.eq {a} {b})", f"Global B {a} {b}")
        for proof in [".betaFst hx hy", ".betaSnd hy hx", ".betaSnd hx hy",
                      ".betaFst hy hx", ".eta hz"]:
            s = replace(s, f"⟨w, {proof}⟩", f"⟨⟨w, {proof}⟩, {proof}⟩")
    if name == "Derived/Extension/ProductComputation.lean":
        for v in ["x", "y"]:
            s = replace(s, f"Holds U (.eq {v}' {v})", f"Global U {v}' {v}")
            s = replace(s, f"⟨h.wf, e{v}.proof.symm⟩", f"e{v}.symm")
    return s


def remove_comparison(name, text):
    if name == "Derivation":
        start, stop = "  /-- Shape-relative variant of (2.2)", "  /-- (*)"
    elif name in ("Regularity", "BaseChange", "Weakening"):
        start, stop = "  | .pointOn ", "  | .star "
    else:
        return text
    pos = text.index(start)
    return text[:pos] + text[text.index(stop, pos):]


parser = ArgumentParser()
parser.add_argument("--with-j", action="store_true", help="Replay both directions with annotated J")
args = parser.parse_args()
old, current = snapshot(DISPLAYED), snapshot(CURRENT)
prefix = "Foundation/RSTT/Ordinary"
if args.with_j:
    annotated = snapshot(WITH_J)
    # Only the eight core files changed by J are overlaid. A retains its
    # own PointBinder and Conversion, including the proof of regularity
    # for whole-cube point comparison. Check the removal on the pre-J pair.
    for name in ("Syntax", "Derivation", "BaseChange", "Weakening",
                 "Substitution", "Inversion", "Regularity", "Congruence"):
        path = f"{prefix}/{name}.lean"
        if remove_comparison(name, current[path]) != old[path]:
            raise ValueError(f"Unaccounted difference in {name}")
        current[path] = annotated[path]
        old[path] = remove_comparison(name, current[path])
    for rule in ("idElim", "jBeta", "jEq"):
        if f"  | {rule} :" not in old[prefix + "/Derivation.lean"]:
            raise ValueError(f"Missing J rule {rule}")
    print("Using annotated J from", WITH_J)

# The replay functions put each source inductive over its target's syntax.
# Check the pinned raw data and the entire common judgment signature first.
for part in ("Syntax.lean", "Suffix.lean"):
    path = prefix + "/" + part
    if old[path] != current[path]:
        raise ValueError(f"Replay needs matching {part}")
derivation = prefix + "/Derivation.lean"
c = current[derivation]
start = c.index("  /-- Shape-relative variant of (2.2)")
stop = c.index("  /-- (*)", start)
if c[:start] + c[stop:] != old[derivation]:
    raise ValueError("C must differ from A only by the pointOn rule")

for path, text in current.items():
    emit(path, text)  # Shared cube, tope and simplicial layers, and unmodified C.
    if path == prefix + ".lean" or path.startswith(prefix + "/"):
        name = path[len(prefix) + 1:]
        body = restrict(name, text)
        emit(path.replace("Ordinary", "Absolute"), body.replace("Ordinary", "Absolute"))
        # Bring just the pre-computation part of the new product proof into A.
        if path in old:
            a = old[path]
        elif name in {"Derived/Extension/Common.lean", "Derived/Extension/ProductOrder.lean",
                      "Derived/Extension/ProductFaces.lean"}:
            a = text
        else:
            continue
        emit(path.replace("Ordinary", "Displayed"), a.replace("Ordinary", "Displayed"))
        if path in old:
            for system in ("Evaluation", "Variable"):
                body = extend(name, a, system == "Variable", replace)
                emit(path.replace("Ordinary", system), body.replace("Ordinary", system))
comparisons(ROOT, emit, replace, old[derivation], current[derivation])
print("Reconstructed A, B, C, A + E, A + variable E and derivation replay")
