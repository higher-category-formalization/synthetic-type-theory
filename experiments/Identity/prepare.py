"""Reproduce the curried J comparison independently of live Foundation."""
from io import BytesIO
from pathlib import Path
from subprocess import check_output, run
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "b07eda4fb1fe134fc8810882fefcbf2e1f48497e:formalization/Foundation"
data = check_output(["git", "archive", "--format=zip", BASE], cwd=ROOT)
for edition in ("Annotated", "Erased"):
    target = HERE / edition
    with ZipFile(BytesIO(data)) as src:
        src.extractall(target)
    # The second patch adds annotations to the first experiment.
    for name in (["Erased", "Annotate"] if edition == "Annotated" else ["Erased"]):
        run(["git", "apply", "--unidiff-zero", "--directory=" + target.relative_to(ROOT).as_posix(),
             str(HERE / (name + ".patch"))], cwd=ROOT, check=True)
    probe = (HERE / "Loops.lean").read_text(encoding="utf-8")
    if edition == "Erased":
        probe = probe.replace(".j (A.jType a (loops A a move)) d", ".j d")
        probe = probe.replace("def probe (A", "def probe (_A").replace(
            "(move : Bool) : Tm S n m :=", "(_move : Bool) : Tm S n m :=")
        probe = probe.replace("end IdentityProbe", """theorem collision (A : Ty S n m) (a d q : Tm S n m) :
    probe A a d q false = probe A a d q true := rfl

end IdentityProbe""")
    (target / "Loops.lean").write_text(probe, encoding="utf-8", newline="\n")
