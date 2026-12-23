"""Run from any directory. Set KANI to the installed standalone executable."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
KANI = os.getenv("KANI", "kani")


def check(path, *args, expected_failure=False):
    proc = subprocess.run(
        [KANI, path.name, "--output-format", "terse", *args],
        cwd=path.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(proc.stdout, flush=True)
    if expected_failure:
        if not proc.returncode or "assertion failed: next <= ENTRY" not in proc.stdout:
            raise SystemExit("Negative control did not fail for the intended reason")
        return
    proc.check_returncode()
    required = 6 if path.name == "capacity.rs" else 1
    import re
    counts = re.findall(r"(\d+) of (\d+) cover properties satisfied", proc.stdout)
    if any(a != b for a,b in counts) or sum(int(b) for _,b in counts) != required:
        raise SystemExit("Missing or unsatisfied reachability checks")


if __name__ == "__main__":
    subprocess.run(["sha256sum", "-c", "sources.sha256"], cwd=HERE, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        subprocess.run([sys.executable, "-B", "generate.py", tmp], cwd=HERE, check=True)
        source = folder / "capacity.rs"
        shutil.copyfile(HERE / source.name, source)
        check(source)
        shutil.copyfile(HERE / "path.rs", folder / "path.rs")
        check(folder / "path.rs")
        mutant = folder / "mutant.rs"
        mutant.write_text(source.read_text().replace("high * 10 +", "high * 11 +"))
        check(mutant, "--harness", "loop_induction", expected_failure=True)
        for bits in (64,32):
            check(folder / f"replay{bits}.rs")
        if "--full" in sys.argv:
            for bits in (64,32):
                check(folder / f"last{bits}.rs")
