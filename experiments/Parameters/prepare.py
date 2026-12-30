"""Replay the universe extension on the pinned A + E core with annotated J."""
from io import BytesIO
from pathlib import Path
from subprocess import check_output, run
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "53e37c5f2e6e8e81d84deebe54de9c1749b78e7a:experiments/PointComparison"
STAGE = HERE / "generated" / "inputs"
TARGET = HERE / "generated" / "ParamTheory"

data = check_output(["git", "archive", "--format=zip", BASE,
                     "prepare.py", "evaluation.py", "PointComparison/Evaluation.lean"], cwd=ROOT)
with ZipFile(BytesIO(data)) as src:
    src.extractall(STAGE)
script = STAGE / "prepare.py"
script.write_text(script.read_text(encoding="utf-8").replace("cwd=ROOT.parents[1]", "cwd=ROOT.parents[3]"),
                  encoding="utf-8")
run([sys.executable, str(script), "--with-j"], cwd=ROOT, check=True)

def export(path, dest):
    body = path.read_text(encoding="utf-8").replace("Foundation.RSTT.Evaluation.", "ParamTheory.")
    body = body.replace("RSTT.Evaluation", "RSTT.Parameter").replace("Evaluation.", "Parameter.")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(body, encoding="utf-8", newline="\n")

core = STAGE / "generated/Foundation/RSTT/Evaluation"
for file in core.rglob("*.lean"):
    export(file, TARGET / file.relative_to(core))
export(STAGE / "PointComparison/Evaluation.lean", TARGET / "Comparison.lean")
patch = (HERE / "Parameters.patch").read_text(encoding="utf-8").encode()
run(["git", "-c", "core.autocrlf=false", "apply", "--unidiff-zero",
     "--directory=" + TARGET.relative_to(ROOT).as_posix(), "-"], input=patch, cwd=ROOT, check=True)
