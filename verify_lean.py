"""Build and replay the A402918 proofs in a temporary Lean search path."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED = ("rank", "firstPeriod", "loop1", "loop2", "loop3", "outside", "closedForm", "generatingFunction", "allCoefficients")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, env=None):
    p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    if p.returncode:
        raise RuntimeError(p.stdout or f"{cmd[0]} exited with {p.returncode}")
    return p.stdout.strip()


def verify():
    source = (ROOT / "Area.lean").read_bytes()
    version = run("lean", "--version")
    prefix = Path(run("lean", "--print-prefix"))
    checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        output = run("lean", "-DwarningAsError=true", "-o",
                     str(Path(tmp) / "Area.olean"), "Area.lean", env=env)
        reports = re.findall(r"'Spirolateral\.(\w+)' depends on axioms: \[([^\]]*)\]", output)
        if tuple(name for name, _ in reports) != EXPECTED:
            raise RuntimeError("Missing or unexpected axiom reports\n" + output)
        for name, axioms in reports:
            if set(axioms.split(", ")) - ALLOWED:
                raise RuntimeError(f"Unexpected axiom in {name} ({axioms})")
        replay = run(str(checker), "--verbose", "Area", env=env)
        if "replaying Area" not in replay:
            raise RuntimeError("Missing replay confirmation\n" + replay)
    if source != (ROOT / "Area.lean").read_bytes():
        raise RuntimeError("Lean source changed during verification")
    report = "\n".join([version, "Area.lean SHA256 " + hashlib.sha256(source).hexdigest(),
                        output, replay, "Lean and leanchecker exited with code 0."])
    (ROOT / "lean-check.txt").write_text(report + "\n", encoding="utf8")
    print(report)


if __name__ == "__main__":
    verify()
