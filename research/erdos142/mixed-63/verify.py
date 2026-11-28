"""Verify the p=61 witnesses and replay the packaged upper certificate."""
import hashlib
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CNF_HASH = "10e70694efba6fd9872f3bf7a70433e114ffe13de2f766b5f5196e460a200eb1"
PROOF_HASH = "a398cc109017b81a04e3fc3f5686b13bf03573e4cfbe11a1b38866d88789b248"


def check_hash(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    if digest.hexdigest() != expected:
        raise ValueError(f"Unexpected SHA-256 for {path.name}: {digest.hexdigest()}")


def witnesses():
    for n in (3783, 3784, 3785):
        holes = {61 * j + 1 for j in range(1, 62)} | set(range(3784, n + 1))
        if n - len(holes) != 3722 or not all(1 <= x <= n for x in holes):
            raise ValueError(f"Wrong witness for length {n}")
        count = 0
        for step in range(1, (n - 1) // 62 + 1):
            for start in range(1, n - 62 * step + 1):
                if holes.isdisjoint(range(start, start + 63 * step, step)):
                    raise ValueError(f"Missed progression ({start}, {step}) in [1,{n}]")
                count += 1
        print(f"[1,{n}]: {len(holes)} holes meet all {count} progressions.", flush=True)


def run_checker(command, marker):
    check = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True)
    print(check.stdout, end="", flush=True)
    if check.returncode != 0 or marker not in check.stdout.splitlines():
        raise RuntimeError(f"{command[0]} did not verify the certificate")


def main():
    witnesses()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cnf, proof, hints = (work / name for name in ("upper.cnf", "core.drat", "hints.lrat"))
        subprocess.run([sys.executable, "-B", HERE / "rows61.py", cnf], check=True)
        check_hash(cnf, CNF_HASH)
        with lzma.open(HERE / "p61.drat.xz", "rb") as src, proof.open("wb") as dst:
            shutil.copyfileobj(src, dst)
        check_hash(proof, PROOF_HASH)
        for name in ("drat-trim", "lrat-check"):
            subprocess.run([os.environ.get("CC", "cc"), "-O2", "-DLONGTYPE",
                            HERE / f"{name}.c", "-o", work / name], check=True)
        run_checker([work / "drat-trim", cnf, proof, "-i", "-U", "-L", hints], "s VERIFIED")
        run_checker([work / "lrat-check", cnf, hints], "c VERIFIED")
    print("Verified: w2(63;63)=3785; r_63(3783)=r_63(3784)=r_63(3785)=3722.")


if __name__ == "__main__":
    main()
