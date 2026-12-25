# PC-5544 · Improved Certified Order-Three Grothendieck Upper Bound and Exact Two-Qubit Balanced Bell Visibility Lower Bound

**Claim: partial result** for *Exact white-noise thresholds for balanced binary Bell correlations* (`PC-5544`, Official Entry Point).

Addressing the official entry point of **`PC-5544`** (*"Improve certified bounds on a finite-order Grothendieck constant, for example order three or four, with Werner-state tests"*), we establish:

1. **Theorem 1.1 (Self-contained two-qubit balanced-observable reciprocity and even-dimension monotonicity):** For all even $2 \le d_1 \le d_2$, $p_{\mathrm{corr}}(d_2) \le p_{\mathrm{corr}}(d_1)$, and for $d = 2$ (two qubits),
   $$p_{\mathrm{corr}}(2) = \frac{1}{K_G(3)}.$$
2. **Theorem 1.2 (Certified upper bound on $K_G(3)$ and lower bound on $p_{\mathrm{corr}}(2)$):**
   $$K_G(3) \le \frac{10^{24}}{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170} < 1.445134973191,$$
   $$p_{\mathrm{corr}}(2) = \frac{1}{K_G(3)} \ge \frac{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170}{10^{24}} > 0.691976886970,$$
   strictly improving the 19 December 2026 certified bound of T. Correia (`doi:10.5281/zenodo.25418786`; Open Quantum Problems Entry N11: $p_{\mathrm{corr}}(2) \ge 0.691974388176$, $K_G(3) < 1.44514021$), as well as S. Pokutta (`lemmata:2611.00009`, 14 December 2026) and Marseille Team Maths (`hexagon:2612.01243v2`, 11–12 December 2026).

| File | Description |
| --- | --- |
| [`PROOF.md`](PROOF.md) | Self-contained mathematical proofs of Theorems 1.1 and 1.2, outward error bounds, CC BY 4.0 provenance, and bibliography |
| [`PC5544.lean`](PC5544.lean) | Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, `-DwarningAsError=true`, `0` `sorry`) formalization of all eleven algebraic, quantum-state, sub-sector interpolation, harmonic-filter, Legendre-Lyapunov, and rational transfer theorems |
| [`verify_pc5544.py`](verify_pc5544.py) | Standalone Python 3 standard-library exact integer and rational verifier (zero floating-point operations, `5/5` negative tamper controls) |
| [`pc5544_cert.json`](pc5544_cert.json) | Exact integer certificate ($15$ sub-sector interpolated $S^2$ profile pairs at $N=1024, H=320, F=2^{26}$, $K=999$ cutoff, order-$4200$ $\mathrm{SO}(3)$ Dirichlet filter, and $280$ rational latitude cosines with $15 \times 280$ joint weights) |
| [`outputs/verification_output.txt`](outputs/verification_output.txt) | Deterministic reference output of `python3 -I -B -W error verify_pc5544.py` |
| [`AI_TRAJECTORY.md`](AI_TRAJECTORY.md), [`trace/session_trace.jsonl`](trace/session_trace.jsonl) | Chronological UTC development timeline and session trace |

## Reproduce

From the repository root, using Python 3.9+ (standard library only) and Lean 4.35.0 with Mathlib v4.35.0:

```sh
set -eu
python3 -I -B -W error verify_pc5544.py > /tmp/verify_pc5544.out
cmp outputs/verification_output.txt /tmp/verify_pc5544.out
cat /tmp/verify_pc5544.out
rm -f /tmp/verify_pc5544.out

sh check_lean.sh
shasum -a 256 -c SHA256SUMS
```

`PC5544.lean` formalizes the eleven finite-dimensional, algebraic, quantum-correlation, sub-sector norm-deficit, $\mathrm{SO}(3)$ filter-deficit, Legendre-Lyapunov, and rational comparison theorems (`[propext, Classical.choice, Quot.sound]` only); the $S^2$ second-variation harmonic identity, Peter–Weyl / Funk–Hecke zonal expansion, and associated-Legendre recurrence derivations are proved analytically in `PROOF.md`, while all numerical harmonic integrals and Parseval bounds are verified in exact integer arithmetic by `verify_pc5544.py`.
