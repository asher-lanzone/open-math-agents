from collections import Counter
from pathlib import Path
from subprocess import check_output

HERE = Path(__file__).resolve().parent
P7 = (59649589127497217, 5704689200685129054721)
P8 = (1238926361552897, (2**256 + 1) // 1238926361552897)
P8_CHILD = 6813678835133
P9 = (2424833, 7455602825647884208337395736200454918783366342657)
P10 = (45592577, 6487031809)
P11 = (319489, 974849, 167988556341760475137)
P12 = (114689, 26017793, 63766529, 190274191361, 1256132134125569)
CLASSES = {7: P7, 8: P8, 9: P9, 10: P10, 11: P11, 12: P12}
MORE = {
    13: [2710954639361,2663848877152141313],
    14: [116928085873074369829035993834596371340386703423373313],
    15: [1214251009],
    16: [825753601],
    17: [31065037602817],
}
seen = set()
out = []


def certify(p):
    if p in seen:
        return
    seen.add(p)
    name = f"prime_{p}"
    if p < 100000:
        out.append(f"private theorem {name} : Nat.Prime {p} := by norm_num")
        return
    factors = sorted(Counter(map(int, check_output(["gfactor", str(p - 1)], text=True).split(":")[1].split())).items())
    for q, _ in factors:
        certify(q)
    a = next(a for a in range(2, 1000) if pow(a, p-1, p) == 1 and all(pow(a, (p-1)//q, p) != 1 for q, _ in factors))
    product = " * ".join(f"{q} ^ {e}" for q, e in factors)
    cases = " | ".join(f"h{q}" for q, _ in factors)
    line = [f"private theorem {name} : Nat.Prime {p} := by",
            f"  apply lucas_primality {p} ({a} : ZMod {p}) (by reduce_mod_char)",
            "  intro q hq hd",
            f"  rw [show {p} - 1 = {product} by decide] at hd",
            "  simp only [hq.dvd_mul" + (", or_assoc" if len(factors)>2 else "") + "] at hd",
            f"  rcases hd with {cases}" if len(factors)>1 else f"  rename_i h{factors[0][0]}" ]
    for q, _ in factors:
        prefix = "  · " if len(factors)>1 else "  "
        indent = "    " if len(factors)>1 else "  "
        line += [prefix + f"have eq := (Nat.prime_dvd_prime_iff_eq hq prime_{q}).mp (hq.dvd_of_dvd_pow h{q})",
                 indent+"subst q", indent+"reduce_mod_char", indent+"decide"]
    out.append("\n".join(line))


if __name__ == "__main__":
    for s, factors in (CLASSES | MORE).items():
        for p in factors:
            assert pow(2, 2**s, p) == p-1
            certify(p)
    certify(P8_CHILD)
    certify(78068824171447136188657471)
    (HERE / "Certificates.lean").write_text("import Mathlib\n\nnamespace KernelBounds\n\n" + "\n\n".join(out) + "\n\nend KernelBounds\n")
