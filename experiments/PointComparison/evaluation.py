"""Replay the selected A core with one extra rule. Called by prepare.py."""
import re

# The template has exactly two instances. In the smaller calculus only an
# ordinary variable can occur in the function position. Neither calculus
# imports any ordinary judgment from A, B or C.
RULE = """  /-- Compare evaluations of an empty-boundary shape function.
  The type comparison stays an explicit input. -/
  | evalPoint {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {ψ : Shape I}
      {A : Ty S (n+1) m} {f : Tm S n m} {s t : Point S n} :
      Derivation B Γ (.tm f (.ext (.empty I) ψ A .abort)) →
      Typed B.cube s I → Typed B.cube t I → Holds B (ψ.atPoint s) → Holds B (ψ.atPoint t) →
      Holds B (.eq s t) → Derivation B Γ (.te (A.ps (.single s)) (A.ps (.single t))) →
      Derivation B Γ (.eq (.eval f s) (.eval f t) (A.ps (.single s)))
"""

EXTRA = {
    "Derivation.lean": ("  /-- (2.2).", RULE),
    "BaseChange.lean": ("  | .point hs ht e a =>", """  | .evalPoint f hs ht p q e c => by
    have r := c.rebase hmap
    simp only [Judgment.ps, Ty.point_ps] at r
    simp only [Judgment.ps, Tm.ps, Ty.point_ps]
    exact .evalPoint (f.rebase hmap) (hs.subst hmap.typed) (ht.subst hmap.typed)
      (hmap.holdsAt p) (hmap.holdsAt q) (hmap.holds e) r
"""),
    "Weakening.lean": ("  | .point hs ht e a =>", """  | .evalPoint f hs ht p q e c => by
    have r := c.prepend w0
    simp only [Judgment.sub, Ty.point_sub] at r
    simp only [Judgment.sub, Tm.sub, Ty.point_sub]
    exact .evalPoint (f.prepend w0) hs ht p q e r
"""),
    "Regularity.lean": ("  | .point hs ht e a =>", """  | .evalPoint f hs ht p q _ c =>
    let r := c.regular
    ⟨r.ctx, r.out.1, .evalAt f hs p r.out.1,
      .conv (.evalAt f ht q r.out.2) (.tySym c)⟩
"""),
}


def extend(name, body, variable, replace):
    if name not in EXTRA:
        return body
    anchor, case = EXTRA[name]
    if variable:
        case = case.replace("evalPoint", "evalVar")
        if name == "Derivation.lean":
            case = case.replace("{f : Tm S n m}", "{i : Fin m}")
            case = case.replace(".tm f ", ".tm (.var i) ").replace(".eval f ", ".eval (.var i) ")
    return replace(body, anchor, case + anchor)


def replay(source, family, target, special, lemma):
    """Reproduce one source inductive over the target's identical syntax.
    Generate a plain Lean structural recursion. Only special needs a lemma.
    All other constructors are copied, replaying their derivation premises.
    """
    rules = source[source.index("inductive Derivation"):source.index("/-- Derivability")]
    cases = []
    for chunk in rules.split("\n  | ")[1:]:
        name, signature = chunk.split(None, 1)
        signature = re.sub(r"{[^}]*}", "", signature.split("/--", 1)[0])
        inputs = signature.split(":", 1)[1].split("→")[:-1]
        args = [f"x{i}" for i in range(len(inputs))]
        mapped = [f"({x}.replay)" if ty.strip().startswith("Derivation ") else x
                  for x, ty in zip(args, inputs)]
        head = lemma if name == special else "." + name
        cases.append(f"  | .{name} {' '.join(args)} => {head} {' '.join(mapped)}")
    body = "\n".join(cases)
    return f"""
namespace RSTT.{target}

variable {{S : Signature}} {{T : Theory S}}

{rules.replace("Derivation", family)}
def {family}.replay {{n m : Nat}} {{B : Base T n}} {{Γ : Ctx S n m}} {{z : Judgment S n m}}
    (d : {family} B Γ z) : Derivation B Γ z :=
  match d with
{body}

end RSTT.{target}
"""


def reduction(proof, replace):
    """Use the same three inductions in A, parameterized only by One."""
    s = """import PointComparison.Minimal
import Foundation.RSTT.Displayed.Derived.Pi

/-! Stage 1 uses the E₁ hypothesis, specialized by (*), in the empty context.
No declarations of any other ordinary system are in this import closure. -/
""" + proof[proof.index("namespace RSTT.Evaluation"):]
    s = s.replace("RSTT.Evaluation", "RSTT.Displayed")
    # RSTT.Displayed.BaseMap.swapShapes is also defined by Exchange.
    s = s.replace("swapShapes", "swapComparison")
    s = replace(s, "  hs : Typed B.cube", "  one : One T ψ\n  hs : Typed B.cube")
    s = replace(s, "Derivation.evalPoint (", "r.one.closed (")
    s = replace(s, "use E once", "use E₁ and (*)")
    s = replace(s, "⟨r.hs.subst", "⟨r.one, r.hs.subst")
    s = replace(s, "def admissible {Γ", "def fromOne (one : One T ψ) {Γ")
    s = replace(s, "⟨hs, ht, p, q, e⟩", "⟨one, hs, ht, p, q, e⟩")
    return replace(s, "end RSTT.Displayed", """def One.onShape (h : One T ψ) : On T ψ where
  apply := fromOne h

end RSTT.Displayed""")


def comparisons(root, emit, replace, baseline, current):
    proof = (root / "PointComparison/Evaluation.lean").read_text(encoding="utf-8")
    emit("Replay/Reduction.lean", reduction(proof, replace))
    emit("Replay/Variable.lean",
         "import PointComparison.Variables\n" + proof.replace("Evaluation", "Variable"))
    general = extend("Derivation.lean", baseline, False, replace)
    variable = extend("Derivation.lean", baseline, True, replace)
    emit("Replay.lean", """import Replay.Variable
import PointComparison.Evaluation
import PointComparison.Converse
""" + replay(current, "FromC", "Evaluation", "pointOn", "admissible")
         + replay(general, "FromE", "Ordinary", "evalPoint", "RSTT.Ordinary.evalPoint")
         + replay(general, "FromE", "Variable", "evalPoint", "Derivation.evalPoint")
         + replay(variable, "FromVar", "Evaluation", "evalVar", "Derivation.evalPoint"))
