# PC-5544 · Development timeline

Model: Gemini series

## 2026-12-24 10:17:34 – 12:30:00 UTC

Reviewed the official `PC-5544` statement (*Exact white-noise thresholds for balanced binary Bell correlations*) and its official entry point (*"Improve certified bounds on a finite-order Grothendieck constant, for example order three or four, with Werner-state tests"*). Surveyed primary literature through December 2026, including Acín–Gisin–Toner (`arXiv:quant-ph/0606138`), Vértesi–Pál (`arXiv:0812.1572`), Krivine (1979), Hirsch et al. (`arXiv:1609.06114`), Designolle et al. (`arXiv:2302.04721`, `arXiv:2409.03739`), Márton et al. (`arXiv:2611.22893`), Porto–Designolle–Quintino (`arXiv:2612.28059`), Marseille Team Maths (`hexagon:2612.01243v2`, `doi:10.5281/zenodo.25087810`), Pokutta (`lemmata:2611.00009`), Singh (`hexagon:2612.01714v3`), Bene–Vértesi (`hexagon:2612.03114v1`), and prior Physics Commons contributions (`#3984`, `#4037`, `#4044`).

## 2026-12-24 12:30:00 – 15:33:00 UTC

Derived the elementary dimension-preserving 3D unit-ball midpoint proof of $p_{\mathrm{corr}}(2) = 1/K_G(3)$ and balanced block-diagonal padding proof of $p_{\mathrm{corr}}(d_2) \le p_{\mathrm{corr}}(d_1)$ (Theorem 1.1). Built an initial outward-rounded spherical harmonic integration and profile-conditioned latitude rounding pipeline, formalized the core algebraic and Lyapunov recurrence identities in Lean 4.35.0 (`PC5544.lean`), and ran an independent line-by-line audit against December 2026 preprints and Zenodo archives.

## 2026-12-24 15:33:00 – 17:44:00 UTC

During the audit against Open Quantum Problems Entry N11 and Zenodo, identified T. Correia's 19 December 2026 deposit (`doi:10.5281/zenodo.25418786`, CC BY 4.0) establishing $p_{\mathrm{corr}}(2) \ge 0.691974388176$ and $K_G(3) < 1.44514021$ using 15 sub-sector interpolated $S^2$ profile pairs ($N = 1024, H = 320, F = 2^{26}$) integrated to $K = 851$ with a profile-independent 17-point latitude ring law and the Poisson kernel $(1 + x \cdot y)^{6{,}000{,}000}$. Diagnosed three quantitative bottlenecks in Correia's construction: (i) the profile-independent product latitude law and $K = 851$ cutoff, (ii) the degree-one loss $1 - B_1 \approx 3.333 \times 10^{-7}$ of the Poisson kernel, and (iii) unrefined profile heights under profile-dependent latitude multipliers.

Implemented three combined improvements:
1. Extended exact outward associated-Legendre integration from $K = 851$ to **$K = 999$** (`500` odd harmonic layers) with machine-certified six-tier fixed-point recurrence error bounds and exact sub-sector $L^2$ norm-deficit accounting.
2. Replaced the Poisson kernel by an order-$M = 4200$ compactly supported $\mathrm{SO}(3)$ Dirichlet-eigenmode character-square filter $b_k = \lfloor 10^7 \sin(\frac{\pi(k+1)}{4202})\rceil$ (reducing degree-one filter loss by $3.56\times$ to $1 - F_1 = 9.349 \times 10^{-8}$ and vanishing identically for $n \ge 8401$) coupled with a Dantzig–Wolfe column-generation linear program over $280$ rational latitude cosines ($497$ positive joint weights) and sub-grid Augmented-Lagrangian L-BFGS-B refinement of the 15 CC BY 4.0 profile pairs (`pc5544_cert.json`).
3. Updated `PROOF.md`, `verify_pc5544.py`, and `PC5544.lean` (`11` theorems, `0` `sorry`) with complete CC BY 4.0 provenance attribution across Correia (`zenodo.25418786`), Marseille Team Maths (`zenodo.25087810`, `hexagon:2612.01243v2`), and Pokutta (`lemmata:2611.00009`).

## 2026-12-25 01:15:50 – 01:24:40 UTC

Executed final clean-room cross-version verification of `python3 -I -B -W error verify_pc5544.py` (byte-identical deterministic output across Python 3.9 and Python 3.15, zero floating-point operations, `~25`s wall-clock, certifying $L_1 = 691977717327211484361139$, $E = 283725591643699894$, $T = 546631497913625075$, $\text{margin} = 691976886970121927036170$ in units of $10^{-24}$, i.e., $K_G(3) < 1.445134973191$ and $p_{\mathrm{corr}}(2) > 0.691976886970$, plus `5/5` negative tamper controls) and isolated Lean 4.35.0 compilation (`sh check_lean.sh`, `0` warnings, `0` `sorry`, all 11 `#print axioms` checks reporting `[propext, Classical.choice, Quot.sound]`).
