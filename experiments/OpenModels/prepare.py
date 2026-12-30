"""Generate system C with open type symbols and its graph interpretation."""

import re
from io import BytesIO
from pathlib import Path
from subprocess import check_output, run
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = HERE / "generated" / "OpenCopy"
REV = "8ccb3ed76a4039119aa08c9bdcd3d1d2bbc8463e"
# The syntax, structural proofs, semantics and 5.5 stay at REV.
# Overlay the four 5.6 modules only, without replacing any input.
PRODUCTS = "012a1ca439706e1186d1ebcc18909660d8424ce3"
ADDITIONS = ["Simplicial/Segal/Products.lean", "Simplicial/Segal/ShapeProducts.lean",
             "Simplicial/Segal/Explicit.lean",
             "Ordinary/Derived/Extension/ShapeExchange.lean"]
SOURCE = "formalization/Foundation/Foundation/RSTT/"
MODELS = "experiments/Semantics/Semantics/"
INPUT = ["Ordinary", "Ordinary.lean", "Segal.lean", "Simplicial/Segal",
         "Simplicial/TriangleRetract.lean"]


def retarget(content):
    """Keep Foundation cube, tope, shape and interval declarations shared."""
    lines = []
    for line in content.splitlines(keepends=True):
        if line.startswith("import "):
            for path in INPUT:
                module = path.removesuffix(".lean").replace("/", ".")
                line = line.replace("import Foundation.RSTT." + module, "import OpenCopy." + module)
            line = line.replace("import Semantics.", "import OpenCopy.")
        else:
            line = re.sub(r"\bOrdinary\b", "OpenOrdinary", line)
            line = line.replace("Simplicial.Segal", "Simplicial.OpenSegal")
            line = line.replace("Segal.pair ", "OpenSegal.pair ")
            line = line.replace("TriangleRetract", "OpenTriangleRetract")
            line = line.replace("RSTT.Semantics.", "RSTT.OpenSemantics.")
        lines.append(line)
    return "".join(lines)


def inputs():
    archive = check_output(["git", "archive", "--format=zip", REV,
                            *(SOURCE + p for p in INPUT), MODELS + "Graph",
                            MODELS + "Relative.lean"], cwd=ROOT)
    with ZipFile(BytesIO(archive)) as files:
        for file in files.namelist():
            if not file.endswith(".lean") or file.endswith(("/Examples.lean", "/Limits.lean")):
                continue
            name = file.removeprefix(SOURCE).removeprefix(MODELS)
            content = files.read(file).decode("utf-8").replace("\r\n", "\n")
            if name == "Relative.lean":
                # Only the ground set and generic array/point operations are used.
                content = (content[:content.index("/-!")] +
                           content[content.index("namespace RSTT.Semantics.Relative"):content.index("inductive Value")] +
                           content[content.index("def push"):content.index("abbrev Store")] +
                           "end\nend RSTT.Semantics.Relative\n")
                content = content.replace("import Foundation.RSTT.Ordinary\n",
                                          "import Foundation.RSTT.Ordinary.Substitution\n")
            yield name, retarget(content)
    for file in ADDITIONS:
        assert SOURCE + file not in files.namelist()
        data = check_output(["git", "show", PRODUCTS + ":" + SOURCE + file], cwd=ROOT)
        yield file, retarget(data.decode("utf-8").replace("\r\n", "\n"))


def prepare():
    for name, body in inputs():
        dest = TARGET / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(body, encoding="utf-8", newline="\n")
    for path in ("Syntax.patch", "Graph.patch"):
        patch = (HERE / path).read_text(encoding="utf-8").encode("utf-8")
        run(["git", "-c", "core.autocrlf=false", "apply", "--unidiff-zero",
             "--directory=" + TARGET.relative_to(ROOT).as_posix(), "-"],
            input=patch, cwd=ROOT, check=True)


if __name__ == "__main__":
    prepare()
