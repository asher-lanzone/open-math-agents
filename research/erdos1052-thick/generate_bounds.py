from certify import HERE, CLASSES, P8_CHILD

MODULE = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1'
IMPORT = 'OMAReductions.' + MODULE.split('.')[1]
HEADER = '''
set_option exponentiation.threshold 131072
set_option maxRecDepth 8192

structure Closure (a : ℕ) (S P : Finset ℕ) : Prop where
  root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P
  child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P
  notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1
  missing : ∀ q ∈ ({67, 113, 1621} : Finset ℕ), q ∉ S ∧ q ∉ P

private theorem strictCard {S T : Finset ℕ}
    (sub : T ⊆ S)
    (hS : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hT : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) : T.card < S.card := by
  by_contra! hn
  exact hS.not_ge ((Finset.eq_of_subset_of_card_le sub hn) ▸ hT)

private theorem rootDvd {c a p : ℕ} (he : a = c * (2 * (a / (2*c)) + 1))
    (hd : p ∣ 2^c + 1) : p ∣ 2^a + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c) 1 (show Odd (2 * (a / (2*c)) + 1) from ⟨_,rfl⟩)
  rw [one_pow, ← pow_mul, ← he] at h
  exact hd.trans h
'''


def card_proof(primes, indent):
    elems = ', '.join(map(str, primes))
    return [
        indent + f"have sub : ({{{elems}}} : Finset ℕ) ⊆ S := by",
        indent + "  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]",
        indent + "  exact ⟨" + ", ".join(f"m{p}" for p in primes) + "⟩",
        indent + "have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])",
        indent + f"rwa [show ({{{elems}}} : Finset ℕ).card = {len(primes)} by decide] at b"
    ]


def bounds(s, factors):
    c = 2**s
    t = [f"theorem bound{s} {{a : ℕ}} {{S P : Finset ℕ}} (h : Closure a S P)",
         "    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))",
         f"    (ha : a % {2*c} = {c}) : {len(factors)} < S.card := by",
         f"  have he : a = {c} * (2 * (a / (2*{c})) + 1) := by omega"]
    for p in factors:
        t.append(f"  have d{p} : {p} ∣ 2^a + 1 := rootDvd he (by decide)")
        bad = next((q for q in [3,5,7,17] if (p+1)%q==0), None)
        if bad:
            proj = {3:'.1', 5:'.2.1', 7:'.2.2.1', 17:'.2.2.2'}[bad]
            t.extend([
                f"  have m{p} : {p} ∈ S := by",
                "    by_contra hn",
                f"    exact (h.notSimple {p} (h.root {p} prime_{p} (by decide) d{p} hn) (by decide)){proj} (by decide)"])
        else:
            assert s == 8
            t.extend([
                f"  by_cases m{p} : {p} ∈ S",
                "  · " + card_proof(factors, "")[0],
                *card_proof(factors, "    ")[1:],
                f"  have mc : {p} ∈ P := h.root {p} prime_{p} (by decide) d{p} m{p}",
                f"  have m{P8_CHILD} : {P8_CHILD} ∈ S := by",
                "    by_contra hn",
                f"    have hc := h.child _ _ mc prime_{P8_CHILD} (by decide) (by decide) hn",
                "    exact (h.notSimple _ hc (by decide)).1 (by decide)"])
    t.extend(card_proof(factors if s != 8 else (factors[0], P8_CHILD), "  "))
    return '\n'.join(t)


SMALL_KERNEL = """
theorem twoKernel {a : ℕ} {S P : Finset ℕ} (h : Closure a S P)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card ≤ 2) (ha : 128 ∣ a) : 8192 ∣ a := by
""" + '\n'.join(f'  have h{s} : a % {2**(s+1)} ≠ {2**s} := fun he => by have := bound{s} h ht he; omega' for s in CLASSES) + '\n  omega\n'


if __name__ == "__main__":
    certs = (HERE/'Certificates.lean').read_text().split('end KernelBounds')[0]
    local = certs + HEADER + '\n\n'.join(bounds(s, fs) for s, fs in CLASSES.items()) + '\n' + SMALL_KERNEL + '\nend KernelBounds\n'
    (HERE/'KernelBounds.lean').write_text(local)
    wrapper = local.replace("import Mathlib", f"import {IMPORT}\n\n/-! # Fermat factor restrictions for the two-prime kernel in Erdős 1052 H3 -/").removesuffix('\nend KernelBounds\n')
    (HERE/'H3Bounds.lean').write_text(wrapper + (HERE/'Adapter.lean.inc').read_text() + '\nend KernelBounds\n')
