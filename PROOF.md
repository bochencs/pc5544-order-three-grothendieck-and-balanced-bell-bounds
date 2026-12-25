# Improved Certified Order-Three Grothendieck Upper Bound and Exact Two-Qubit Balanced Bell Visibility Lower Bound

**Summary of Main Result (Partial Resolution via the Official Entry Point).** Determining closed-form exact values of the balanced binary Bell white-noise threshold $p_{\mathrm{corr}}(d)$ for all even $d \ge 2$ and its large-$d$ limit $1 / K_G$ remains open. Addressing the official entry point of **PC-5544** (*"Improve certified bounds on a finite-order Grothendieck constant, for example order three or four, with Werner-state tests"*), we prove:

1. **Theorem 1.1 (Self-contained two-qubit reciprocity and even-dimension monotonicity):** For all even local Hilbert-space dimensions $2 \le d_1 \le d_2$, $p_{\mathrm{corr}}(d_2) \le p_{\mathrm{corr}}(d_1)$. For $d = 2$ (two qubits), the uniform threshold across all two-qubit states $\rho$ and all finite families of balanced binary observables $\mathcal{O}_2 = \{A \in M_2(\mathbb{C}) : A^\dagger = A,\, A^2 = I_2,\, \operatorname{Tr}(A) = 0\}$ satisfies the exact identity
   $$
   p_{\mathrm{corr}}(2) = \frac{1}{K_G(3)},
   $$
   attained in the limit of noisy two-qubit singlet (Werner) states $\rho_p^{\psi^-} = p |\psi^-\rangle\langle\psi^-| + (1 - p)\frac{I_4}{4}$.
2. **Theorem 1.2 (Certified upper bound on $K_G(3)$ and lower bound on $p_{\mathrm{corr}}(2)$):** Every finite nonzero real matrix $A \in \mathbb{R}^{n \times m}$ satisfies $Q_3(A) \le U_3^* \, Q_1(A)$, and therefore
   $$
   K_G(3) \le U_3^* := \frac{10^{24}}{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170} < 1.445134973191,
   $$
   $$
   p_{\mathrm{corr}}(2) = \frac{1}{K_G(3)} \ge \frac{1}{U_3^*} = \frac{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170}{10^{24}} > 0.691976886970.
   $$

This strictly improves the standing December 2026 certified bound $p_{\mathrm{corr}}(2) \ge \frac{691{,}974{,}388{,}176}{10^{12}} > 0.69197438$ ($K_G(3) \le \frac{10^{12}}{691{,}974{,}388{,}176} < 1.445140191729 < 1.44514021$) of Correia (19 December 2026, `doi:10.5281/zenodo.25418786`; cataloged on Open Quantum Problems N11), lowering the certified upper bound on $K_G(3)$ by $5.218538 \times 10^{-6}$ (and by $5.236810 \times 10^{-6}$ relative to $1.44514021$) while raising the certified lower bound on $p_{\mathrm{corr}}(2)$ by $2.498794 \times 10^{-6}$. Relative to the earlier December 2026 bounds of Pokutta (14 December 2026, $K_G(3) \le \frac{10^{24}}{691{,}938{,}456{,}143{,}579{,}654{,}902{,}482} < 1.445215237167$, `lemmata:2611.00009`) and Marseille Team Maths (11–12 December 2026, $K_G(3) \le 1.4452157418528$, `hexagon:2612.01243v2`), Theorem 1.2 lowers the certified upper bound on $K_G(3)$ by $8.026398 \times 10^{-5}$ and $8.076866 \times 10^{-5}$, respectively. Every spherical harmonic integral, sub-sector norm deficit, character convolution, outward rounding error bound, and rational inequality is verified from scratch in standalone Python 3 standard-library integer and rational arithmetic (`verify_pc5544.py`, zero floating-point operations), and all eleven algebraic, quantum-state, sub-sector interpolation, filter, Legendre-error, and rational transfer reductions are formalized in Lean 4.35.0 (`PC5544.lean`).

---

## 1. Definitions, Literature Context, and Attribution

### 1.1. Balanced binary Bell thresholds and finite-order Grothendieck constants

Let $d \ge 2$ be an even integer. Denote by $\mathcal{O}_d$ the set of balanced binary observables on $\mathbb{C}^d$: Hermitian operators $A \in M_d(\mathbb{C})$ with $A^\dagger = A$, $A^2 = I_d$, and $\operatorname{Tr}(A) = 0$ (equivalently, eigenvalues $+1$ and $-1$ each of multiplicity $d/2$). For any density operator $\rho$ on $\mathbb{C}^d \otimes \mathbb{C}^d$ ($\rho \ge 0$, $\operatorname{Tr}\rho = 1$) and visibility $p \in [0, 1]$, define the white-noise state
$$
\rho_p := p\,\rho + (1 - p)\frac{I_{d^2}}{d^2}.
$$
Given finite families $A_1, \dots, A_n \in \mathcal{O}_d$ and $B_1, \dots, B_m \in \mathcal{O}_d$, the bipartite product expectations are
$$
E_{ij} := \operatorname{Tr}\bigl[\rho_p (A_i \otimes B_j)\bigr] = p\,\operatorname{Tr}\bigl[\rho (A_i \otimes B_j)\bigr],
$$
where the maximally mixed term vanishes because $\operatorname{Tr}(A_i \otimes B_j) = \operatorname{Tr}(A_i)\operatorname{Tr}(B_j) = 0$.

A local hidden-variable (LHV) correlation model for $(E_{ij}) \in \mathbb{R}^{n \times m}$ is a probability distribution $\mu$ over sign tables $(a, b) \in \{\pm 1\}^n \times \{\pm 1\}^m$ such that $E_{ij} = \mathbb{E}_{(a, b) \sim \mu}[a_i b_j]$ for all $1 \le i \le n$ and $1 \le j \le m$; equivalently, $E$ belongs to the local correlation polytope
$$
\mathcal{L}_{n, m} := \operatorname{conv}\bigl\{a b^\top : a \in \{\pm 1\}^n,\, b \in \{\pm 1\}^m\bigr\} \subset \mathbb{R}^{n \times m}.
$$
The threshold $p_{\mathrm{corr}}(d)$ is the supremum (attained as a maximum by compactness of $\mathcal{L}_{n, m}$ in each finite setting count) of all $p \in [0, 1]$ such that $\bigl(\operatorname{Tr}[\rho_p(A_i \otimes B_j)]\bigr)_{i, j} \in \mathcal{L}_{n, m}$ for every state $\rho$ on $\mathbb{C}^d \otimes \mathbb{C}^d$ and every finite choice of $A_1, \dots, A_n, B_1, \dots, B_m \in \mathcal{O}_d$.

For any integer $r \ge 1$ and any real matrix $M \in \mathbb{R}^{n \times m}$, define
$$
Q_r(M) := \max_{u_1, \dots, u_n \in S^{r-1},\; v_1, \dots, v_m \in S^{r-1}} \sum_{i=1}^n \sum_{j=1}^m M_{ij} \langle u_i, v_j \rangle,
$$
where $S^{r-1} = \{x \in \mathbb{R}^r : \|x\|_2 = 1\}$ and $S^0 = \{-1, +1\}$, so $Q_1(M) = \max_{a \in \{\pm 1\}^n, b \in \{\pm 1\}^m} a^\top M b$. Both $Q_r(M)$ and $Q_1(M)$ are attained by compactness of $(S^{r-1})^{n+m}$ and finiteness of $\{\pm 1\}^{n+m}$, and $Q_1(M) > 0$ whenever $M \ne 0$ (choosing $a_i, b_j$ on a single nonzero entry $M_{i_0 j_0}$ and averaging independently over uniform random signs on all other indices gives expected score $|M_{i_0 j_0}| > 0$). The real Grothendieck constant of order $r$ is
$$
K_G(r) := \sup_{n, m \ge 1,\; M \in \mathbb{R}^{n \times m} \setminus \{0\}} \frac{Q_r(M)}{Q_1(M)}.
$$

### 1.2. Relation to prior literature and CC BY 4.0 provenance

- **Two-qubit reciprocity ($d = 2$) and prior Physics Commons results.** Acín, Gisin, and Toner (*Phys. Rev. A* 73, 062105, 2006, Theorem 1) proved that the two-qubit singlet / Werner state $\rho_p^{\psi^-}$ admits a local model for all projective measurements if and only if $p \le 1 / K_G(3)$. Vértesi and Pál (*Phys. Rev. A* 79, 042106, 2009, Lemma 2) proved that arbitrary pure or mixed states on $\mathbb{C}^d \otimes \mathbb{C}^d$ satisfy $p_c(\rho) \ge 1 / K_G(2d - 1)$, yielding $p_{\mathrm{corr}}(2) = 1 / K_G(3)$ for $d = 2$. On Physics Commons `PC-5544`, Qian and Yu (`#3984`, 19 December 2026) constructed an absolutely convergent rational series for $p_{\mathrm{corr}}(d)$ and proved $p_{\mathrm{corr}}(d) \ge 1 / K_G(d^2 - 1)$; Huang (`#4037`, 19 December 2026) established non-maximally-entangled dominance on $D_{2\nu_2(d)+3}$ for non-power-of-two even $d \ge 6$ and $K_G^{\mathrm{lin}}(\mathcal{O}_6) \ge 1.45593115$; and Qian (`#4044`, 19 December 2026) proved $p_{\mathrm{corr}}^{|\Phi_6^+\rangle}(6) \le 1295/1997$, $K_G(4) \ge 1.4861887987$, and an alternative symmetric-embedding proof of $p_{\mathrm{corr}}(2) = 1 / K_G(3)$ without improving numerical records for $K_G(3)$. On the separate two-qubit general-POVM threshold (`PC-1740`), Huang (`#4156`, 20 December 2026) and Petkov (`#5117`, 22 December 2026) proved $v_{\mathrm{POVM}} \ge 5/8 = 0.625$ and $v_{\mathrm{POVM}} \ge 157{,}991 / 250{,}000 = 0.631964$, respectively. Section 2 below gives an elementary self-contained proof of Theorem 1.1 that avoids dimension lifting by decomposing every two-qubit correlation vector $T v \in B^3$ directly as the midpoint of two unit vectors on $S^2$.
- **Certified upper bounds on $K_G(3)$.** Krivine (*Adv. Math.* 31, 16–30, 1979) proved $K_G(3) \le \pi / [2 \log(1 + \sqrt{2})] \approx 1.7822$; Hirsch, Quintino, Vértesi, Navascués, and Brunner (*Quantum* 1, 3, 2017), Designolle, Iommazzo, Besançon, Knebel, Gelß, and Pokutta (*Phys. Rev. Research* 5, 043059, 2023), Designolle, Vértesi, and Pokutta (*Phys. Rev. A* 113, 022401, 2026), and Porto, Designolle, and Quintino (`arXiv:2612.28059`, 17 December 2026) constructed polyhedral Frank–Wolfe local models reaching $K_G(3) \le 1.454634$ and $K_G(3) \le 1.4470460$. Marseille Team Maths (*The real Grothendieck constant of order four exceeds $3/2$*, `hexagon:2612.01243v2`, 11–12 December 2026, verification archive `doi:10.5281/zenodo.25087810`, CC BY 4.0) introduced the second-variation harmonic inequality at maximizing unit-vector assignments together with 92 piecewise-constant antipodal sign-profile pairs on $S^2$ (evaluated through odd degree $K = 439$ with an order-$4000$ $\mathrm{SO}(3)$ character-square filter and an independent 34-point latitude ring law) to prove $K_G(3) \le \frac{10^{22}}{6{,}919{,}382{,}145{,}104{,}593{,}641{,}942} < 1.4452157418528$. Pokutta (*Bounds for finite-order Grothendieck constants*, `lemmata:2611.00009`, revised 14 December 2026) replaced their product law on the same $K = 439$ profiles by a profile-conditioned latitude distribution, proving $K_G(3) \le \frac{10^{24}}{691{,}938{,}456{,}143{,}579{,}654{,}902{,}482} < 1.445215237167$. Most recently, Correia (*Spherical Profiles for Grothendieck Constants of Orders Three and Four and a Cubic Local Model for Two-Qubit Werner States*, `doi:10.5281/zenodo.25418786`, 19 December 2026, CC BY 4.0; Open Quantum Problems N11) constructed 15 odd $[-1, 1]$-valued sub-sector interpolated profile pairs ($N = 1024, H = 320, F = 2^{26}$) evaluated through odd degree $K = 851$ with a profile-independent 17-point latitude ring law and the polynomial Poisson kernel $(1 + x \cdot y)^{6{,}000{,}000}$, certifying $a_1 \ge 0.691975720766$, $\sum_{3 \le n \le 851} |a_n| \le 5.84646 \times 10^{-7}$, tail $\le 7.47945 \times 10^{-7}$, and $p_{\mathrm{corr}}(2) \ge 0.691974388176 > 0.69197438$ ($K_G(3) < 1.44514021$).
- **Origin of the improvement in Theorem 1.2 and explicit CC BY 4.0 attribution.** Three bottlenecks remained in Correia's 19 December 2026 construction:
  1. *Profile-independent latitude ring law and $K = 851$ harmonic cutoff.* Using a single product distribution $w_i q_j$ forced all 15 profiles — including low-amplitude smooth profiles whose harmonic energy decays rapidly — to undergo the same latitude damping ($\mathbb{E}[1 - t] \approx 9.2 \times 10^{-6}$, losing $6.37 \times 10^{-6}$ on $a_1$) while placing degrees $853 \le n \le 999$ into the unconditional Parseval tail. Extending exact outward associated-Legendre integration to **$K = 999$** (`500` odd layers) and solving a Dantzig–Wolfe column-generation linear program for a profile-conditioned joint distribution over $280$ rational latitude cosines ($497$ positive weights) cuts $E = \sum_{3 \le n \le 999} |a_n|$ by more than half (from $5.846 \times 10^{-7}$ down to $2.837 \times 10^{-7}$), reduces the Parseval tail $T$ (from $7.479 \times 10^{-7}$ down to $5.466 \times 10^{-7}$), and lifts $L_1$ by $+1.997 \times 10^{-6}$ to $0.691977717327$.
  2. *Compactly supported $\mathrm{SO}(3)$ Dirichlet-eigenmode character-square filter ($M = 4200$).* Replacing the Poisson kernel $(1 + x \cdot y)^{6{,}000{,}000}$ (degree-one loss $1 - B_1 = 2 / 6{,}000{,}002 \approx 3.333 \times 10^{-7}$ and slow Gaussian decay out to degree $14{,}501$) by the order-$4200$ $\mathrm{SO}(3)$ character-square filter $b_k = \lfloor 10^7 \sin(\frac{\pi(k + 1)}{4202}) \rceil$ ($0 \le k \le 4200$) cuts the degree-one filter loss by **$3.56\times$** to $1 - F_1(b) = 9.349 \times 10^{-8}$ while vanishing identically for all $n \ge 8401$.
  3. *Sub-grid Augmented-Lagrangian L-BFGS-B refinement and CC BY 4.0 provenance.* Under Creative Commons Attribution 4.0 (`CC BY 4.0`), the 15 interpolated $S^2$ profile pairs in `pc5544_cert.json` were obtained by sub-grid L-BFGS-B refinement of Correia's 15-profile table (`profiles.txt`, `doi:10.5281/zenodo.25418786`, refining $15{,}358$ of $15{,}360$ half-sector entries by up to $49{,}445 / 2^{26} \approx 7.37 \times 10^{-4}$ height steps, mean shift $4.47 \times 10^{-5}$ height steps) coupled with our profile-dependent latitude multipliers, and adopt Correia's sub-sector convex height interpolation ($H = 320, F = 2^{26}$) and exact $L^2$ norm-deficit accounting (`sphere.py` and `verify.py`, CC BY 4.0). In `verify_pc5544.py`, the 920-bit outward fixed-point Chebyshev angle and $\operatorname{sinc}$ interval routines adapt Marseille Team Maths' `profile_integrals.py` (`doi:10.5281/zenodo.25087810` and `hexagon:2612.01243v2`, CC BY 4.0), and the $10^{-28}$-mesh integer Legendre evaluation adapts Pokutta's `direct.py` (`lemmata:2611.00009`).

---

## 2. Exact Two-Qubit Reciprocity and Even-Dimension Monotonicity

### 2.1. Bloch characterization of $\mathcal{O}_2$ and general-state contraction

**Lemma 2.1 (Bloch parameterization of $\mathcal{O}_2$).** *Let $\sigma_1 = \bigl(\begin{smallmatrix}0 & 1 \\ 1 & 0\end{smallmatrix}\bigr)$, $\sigma_2 = \bigl(\begin{smallmatrix}0 & -i \\ i & 0\end{smallmatrix}\bigr)$, $\sigma_3 = \bigl(\begin{smallmatrix}1 & 0 \\ 0 & -1\end{smallmatrix}\bigr)$ be the Pauli matrices, and for $u = (u_1, u_2, u_3) \in \mathbb{R}^3$ write $\Sigma(u) := u_1 \sigma_1 + u_2 \sigma_2 + u_3 \sigma_3 = \bigl(\begin{smallmatrix}u_3 & u_1 - i u_2 \\ u_1 + i u_2 & -u_3\end{smallmatrix}\bigr)$. A matrix $A \in M_2(\mathbb{C})$ belongs to $\mathcal{O}_2$ if and only if $A = \Sigma(u)$ for a unique unit vector $u \\in S^2$.*

*Proof.* Write $A = \bigl(\begin{smallmatrix}z_{00} & z_{01} \\ z_{10} & z_{11}\end{smallmatrix}\bigr)$ with $z_{jk} = x_{jk} + i y_{jk}$ ($x_{jk}, y_{jk} \in \mathbb{R}$). The condition $A^\dagger = A$ is equivalent to $y_{00} = y_{11} = 0$, $x_{10} = x_{01}$, and $y_{10} = -y_{01}$. Adding $\operatorname{Tr}(A) = z_{00} + z_{11} = 0$ gives $x_{11} = -x_{00}$, so $A = \Sigma(u)$ with $u = (x_{01}, -y_{01}, x_{00}) \in \mathbb{R}^3$ uniquely determined by $u_a = \frac{1}{2}\operatorname{Tr}(A \sigma_a)$. Direct multiplication yields $\Sigma(u)^2 = (u_1^2 + u_2^2 + u_3^2) I_2$, so $A^2 = I_2$ holds if and only if $u_1^2 + u_2^2 + u_3^2 = 1$. (Formalized as `balancedQubitObservable_bloch` in `PC5544.lean`.) $\square$

**Lemma 2.2 (Spin-correlation contraction and 3D unit-ball midpoint decomposition).** *Let $\rho$ be any density operator on $\mathbb{C}^2 \otimes \mathbb{C}^2$, and define its real spin-correlation matrix $T \in \mathbb{R}^{3 \times 3}$ by $T_{ab} := \operatorname{Tr}[\rho(\sigma_a \otimes \sigma_b)]$ for $a, b \in \{1, 2, 3\}$. Then:*

1. *For every $u, v \in \mathbb{R}^3$, $\operatorname{Tr}[\rho(\Sigma(u) \otimes \Sigma(v))] = u^\top T v$.*
2. *For every $v \in S^2$, the vector $z := T v \in \mathbb{R}^3$ satisfies $\|z\|_2 \le 1$.*
3. *Every $z \in \mathbb{R}^3$ with $\|z\|_2 \le 1$ admits an explicit representation $z = \frac{1}{2}(w^+ + w^-)$ with $w^+, w^- \in S^2 \subset \mathbb{R}^3$.*

*Proof.* (1) follows by bilinearity of the tensor product and trace. For (2), fix $v \in S^2$; for any $u \in S^2$, Lemma 2.1 gives $\Sigma(u)^\dagger = \Sigma(u)$, $\Sigma(v)^\dagger = \Sigma(v)$, and $\Sigma(u)^2 = \Sigma(v)^2 = I_2$, so $C := \Sigma(u) \otimes \Sigma(v)$ satisfies $C^\dagger = C$ and $C^2 = I_4$. Consequently $(I_4 \mp C)^\dagger(I_4 \mp C) = 2(I_4 \mp C) \ge 0$, whence
$$
0 \le \operatorname{Tr}\bigl[\rho(I_4 \mp C)\bigr] = 1 \mp u^\top (T v), \qquad |u \cdot z| \le 1 \quad \forall u \in S^2.
$$
If $z = 0$ then $\|z\|_2 = 0 \le 1$; otherwise testing $u = z / \|z\|_2 \in S^2$ gives $\|z\|_2 = u \cdot z \le 1$ (`twoQubitCorrelationContraction` in `PC5544.lean`).

For (3), let $s := \sqrt{1 - \|z\|_2^2} \ge 0$. If $z_1^2 + z_2^2 = 0$, set $w^\pm := (\pm s, 0, z_3)$; then $\|w^\pm\|_2^2 = s^2 + z_3^2 = 1$ and $\frac{1}{2}(w^+ + w^-) = (0, 0, z_3) = z$. Otherwise $r := \sqrt{z_1^2 + z_2^2} > 0$; setting $n_\perp := (-z_2 / r, z_1 / r, 0) \in S^2$ gives $n_\perp \cdot z = 0$, so $w^\pm := z \pm s\,n_\perp$ satisfies $\|w^\pm\|_2^2 = \|z\|_2^2 + s^2 = 1$ and $\frac{1}{2}(w^+ + w^-) = z$ (`unitBallMidpointDecomposition` in `PC5544.lean`). $\square$

**Lemma 2.3 (Polytope separation for $\mathcal{L}_{n, m}$).** *A matrix $E \in \mathbb{R}^{n \times m}$ belongs to $\mathcal{L}_{n, m}$ if and only if $\sum_{i, j} M_{ij} E_{ij} \le Q_1(M)$ for every $M \in \mathbb{R}^{n \times m}$.*

*Proof.* $\mathcal{L}_{n, m}$ is the convex hull of the finite nonempty set $\{a b^\top : a \in \{\pm 1\}^n, b \in \{\pm 1\}^m\}$, hence is compact and convex in $\mathbb{R}^{n \times m}$ with support function $h_{\mathcal{L}_{n, m}}(M) = \max_{a, b} \sum_{i, j} M_{ij} a_i b_j = Q_1(M)$. By the finite-dimensional separating-hyperplane (Farkas–Minkowski) theorem, a closed convex set equals the intersection of its supporting half-spaces. $\square$

### 2.2. Proof of Theorem 1.1

*Proof of Theorem 1.1.* We first prove $p_{\mathrm{corr}}(d_2) \le p_{\mathrm{corr}}(d_1)$ for all even $2 \le d_1 \le d_2$. Write $d_2 = d_1 + 2m$ with $m \ge 0$, and embed $\mathbb{C}^{d_1} \hookrightarrow \mathbb{C}^{d_2} = \mathbb{C}^{d_1} \oplus \mathbb{C}^{2m}$ via the first $d_1$ coordinates, with orthogonal projection $\Pi_{d_1}$. Define the fixed balanced diagonal operator $D_{2m} := I_m \oplus (-I_m)$ on $\mathbb{C}^{2m}$ (vacuous if $m = 0$). For every $A \in \mathcal{O}_{d_1}$, the block-diagonal operator $\widetilde{A} := A \oplus D_{2m} \in M_{d_2}(\mathbb{C})$ satisfies $\widetilde{A}^\dagger = \widetilde{A}$, $\widetilde{A}^2 = A^2 \oplus D_{2m}^2 = I_{d_2}$, and $\operatorname{Tr}(\widetilde{A}) = \operatorname{Tr}(A) + m - m = 0$ (whose scalar trace and involution arithmetic are checked in `evenDimensionPaddingPreservation` of `PC5544.lean`), so $\widetilde{A} \in \mathcal{O}_{d_2}$. For any state $\rho$ on $\mathbb{C}^{d_1} \otimes \mathbb{C}^{d_1}$, its zero-padded extension $\widetilde{\rho} := (\Pi_{d_1} \otimes \Pi_{d_1})^\dagger \rho (\Pi_{d_1} \otimes \Pi_{d_1})$ is a valid state on $\mathbb{C}^{d_2} \otimes \mathbb{C}^{d_2}$ satisfying
$$
\operatorname{Tr}\bigl[\widetilde{\rho}_p (\widetilde{A}_i \otimes \widetilde{B}_j)\bigr] = p\,\operatorname{Tr}\bigl[\widetilde{\rho}(\widetilde{A}_i \otimes \widetilde{B}_j)\bigr] = p\,\operatorname{Tr}\bigl[\rho(A_i \otimes B_j)\bigr] = \operatorname{Tr}\bigl[\rho_p(A_i \otimes B_j)\bigr].
$$
Hence every visibility $p \in [0, 1]$ admitting local models for all states and balanced observables in dimension $d_2$ also admits local models for all states and balanced observables in dimension $d_1$, so $p_{\mathrm{corr}}(d_2) \le p_{\mathrm{corr}}(d_1)$.

We now prove $p_{\mathrm{corr}}(2) = 1 / K_G(3)$.

**(i) Lower bound $p_{\mathrm{corr}}(2) \ge 1 / K_G(3)$.** Let $0 \le p \le 1 / K_G(3)$, let $\rho$ be any state on $\mathbb{C}^2 \otimes \mathbb{C}^2$, and let $A_1, \dots, A_n, B_1, \dots, B_m \in \mathcal{O}_2$. By Lemma 2.1, $A_i = \Sigma(u_i)$ and $B_j = \Sigma(v_j)$ for unit vectors $u_i, v_j \in S^2$. By Lemma 2.2, $E_{ij} = \operatorname{Tr}[\rho_p(A_i \otimes B_j)] = p\,u_i^\top (T v_j)$ where each $z_j := T v_j$ satisfies $\|z_j\|_2 \le 1$ and decomposes as $z_j = \frac{1}{2}(w_j^+ + w_j^-)$ with $w_j^+, w_j^- \in S^2$. For every test matrix $M \in \mathbb{R}^{n \times m}$,
$$
\sum_{i, j} M_{ij} E_{ij} = \frac{p}{2}\sum_{i, j} M_{ij} \langle u_i, w_j^+ \rangle + \frac{p}{2}\sum_{i, j} M_{ij} \langle u_i, w_j^- \rangle \le p\,Q_3(M) \le p\,K_G(3)\,Q_1(M) \le Q_1(M),
$$
since $p \ge 0$, $p K_G(3) \le 1$, and $Q_1(M) \ge 0$. By Lemma 2.3, $E \in \mathcal{L}_{n, m}$, so $p_{\mathrm{corr}}(2) \ge 1 / K_G(3)$.

**(ii) Upper bound $p_{\mathrm{corr}}(2) \le 1 / K_G(3)$.** Take the two-qubit singlet $|\psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle)$ and $\rho^{\psi^-} = |\psi^-\rangle\langle\psi^-|$. For any $u, v \in S^2$, direct evaluation of the $4 \times 4$ quadratic form gives $\langle \psi^- | (\Sigma(u) \otimes \Sigma(v)) | \psi^- \rangle = -(u \cdot v)$ and $\operatorname{Tr}(\Sigma(u) \otimes \Sigma(-v)) = 0$, so choosing $A_i = \Sigma(u_i) \in \mathcal{O}_2$ and $B_j = \Sigma(-v_j) \in \mathcal{O}_2$ (`noisySingletExpectation` in `PC5544.lean`) produces the exact correlation table $E_{ij} = p \langle u_i, v_j \rangle$ for any $u_1, \dots, u_n, v_1, \dots, v_m \in S^2$. If $p > 1 / K_G(3)$, choose $\varepsilon := K_G(3) - 1 / p > 0$. By definition of $K_G(3)$ as a supremum, there exist $n, m \ge 1$, a nonzero matrix $M \in \mathbb{R}^{n \times m}$ (so $Q_1(M) > 0$), and maximizing unit vectors $u_1, \dots, u_n, v_1, \dots, v_m \in S^2$ such that $Q_3(M) > (K_G(3) - \varepsilon) Q_1(M) = \frac{1}{p} Q_1(M)$. Then $\sum_{i, j} M_{ij} E_{ij} = p\,Q_3(M) > Q_1(M)$ (`twoQubitThresholdReciprocity` in `PC5544.lean`), which by Lemma 2.3 certifies $E \notin \mathcal{L}_{n, m}$. Thus $p_{\mathrm{corr}}(2) \le 1 / K_G(3)$, establishing $p_{\mathrm{corr}}(2) = 1 / K_G(3)$. $\square$

---

## 3. Universal Second-Variation Bound and Profile-Dependent Latitude Law on $S^2$

### 3.1. Second-variation harmonic inequality at maximizing unit vectors

Equip $S^2 \subset \mathbb{R}^3$ with its rotation-invariant probability area measure $\sigma$. Let $\Pi_n$ denote orthogonal projection in $L^2(\sigma)$ onto real spherical harmonics of degree $n$, and let $P_n$ denote the degree-$n$ Legendre polynomial normalized by $P_n(1) = 1$ (so $P_1(t) = t$ and $|P_n(t)| \le 1$ on $[-1, 1]$). The following second-variation lemma is due to Marseille Team Maths (`hexagon:2612.01243v2`, Lemma 11.1); we include its complete proof for self-containment.

**Lemma 3.1 (Harmonic bound at maximizing directions).** *Let $A \in \mathbb{R}^{r \times s}$ be a finite real matrix, and let $x_1, \dots, x_r, y_1, \dots, y_s \in S^2$ be unit vectors attaining $Q_3(A) = \sum_{i, j} A_{ij} \langle x_i, y_j \rangle$. Then for every integer $n \ge 1$,*
$$
\left|\sum_{i=1}^r \sum_{j=1}^s A_{ij} P_n(\langle x_i, y_j \rangle)\right| \le Q_3(A).
$$

*Proof.* Set $Q := Q_3(A)$, $\lambda_i := \sum_j A_{ij} \langle x_i, y_j \rangle$, and $\mu_j := \sum_i A_{ij} \langle x_i, y_j \rangle$, so $\sum_i \lambda_i = \sum_j \mu_j = Q$. For any tangent vectors $u_i \perp x_i$ and $v_j \perp y_j$ in $\mathbb{R}^3$ and real $t$, define unit vectors
$$
x_i(t) := \frac{x_i + t u_i}{\sqrt{1 + t^2 \|u_i\|_2^2}}, \qquad y_j(t) := \frac{y_j + t v_j}{\sqrt{1 + t^2 \|v_j\|_2^2}}.
$$
Since $F(t) := \sum_{i, j} A_{ij} \langle x_i(t), y_j(t) \rangle \le Q = F(0)$ for all $t \in \mathbb{R}$ and $F$ is smooth, $F''(0) \le 0$. Expanding $(1 + t^2\|u_i\|_2^2)^{-1/2} = 1 - \frac{1}{2}t^2\|u_i\|_2^2 + O(t^4)$ and using $\langle x_i, u_i \rangle = \langle y_j, v_j \rangle = 0$ gives
$$
F(t) = Q + t \sum_{i, j} A_{ij}\bigl(\langle x_i, v_j \rangle + \langle u_i, y_j \rangle\bigr) + t^2 \left(\sum_{i, j} A_{ij} \langle u_i, v_j \rangle - \frac{1}{2}\sum_i \lambda_i \|u_i\|_2^2 - \frac{1}{2}\sum_j \mu_j \|v_j\|_2^2\right) + O(t^3).
$$
Applying $F''(0) \le 0$ to $(u_i, v_j)$ and to $(u_i, -v_j)$ yields
$$
2\left|\sum_{i, j} A_{ij} \langle u_i, v_j \rangle\right| \le \sum_i \lambda_i \|u_i\|_2^2 + \sum_j \mu_j \|v_j\|_2^2.
$$
Fix $n \ge 1$ and define the homogeneous harmonic polynomial $p_n(x) := \operatorname{Re}(x_1 + i x_2)^n$ on $\mathbb{R}^3$. Its spherical cross-gradient $W_n(x) := x \times \nabla p_n(x)$ satisfies $\langle x, W_n(x) \rangle = 0$ everywhere on $S^2$, does not vanish identically (on $x_3 = 0$, $p_n(\cos\phi, \sin\phi, 0) = \cos(n\phi)$ has tangential gradient of norm $n \ge 1$), and has each Cartesian component in the degree-$n$ harmonic space $\mathcal{H}_n(S^2)$ because the angular-momentum operators $x \times \nabla$ commute with $\Delta_{\mathbb{R}^3}$ and preserve homogeneity degree $n$. For a Haar-random rotation $R \in \mathrm{SO}(3)$, set $u_i := R^{-1} W_n(R x_i) \perp x_i$ and $v_j := R^{-1} W_n(R y_j) \perp y_j$. By orthogonality of $R^{-1}$ and the spherical addition theorem applied to each coordinate of $W_n$,
$$
\mathbb{E}_R\bigl[\langle u_i, v_j \rangle\bigr] = \mathbb{E}_R\bigl[\langle W_n(R x_i), W_n(R y_j) \rangle\bigr] = c_n P_n(\langle x_i, y_j \rangle), \qquad c_n := \int_{S^2} \|W_n(x)\|_2^2\,d\sigma(x) > 0,
$$
and $\mathbb{E}_R[\|u_i\|_2^2] = \mathbb{E}_R[\|v_j\|_2^2] = c_n$. Taking $\mathbb{E}_R$ inside the tangent inequality and using $|\mathbb{E} X| \le \mathbb{E}|X|$ gives $2 c_n \bigl|\sum_{i, j} A_{ij} P_n(\langle x_i, y_j \rangle)\bigr| \le c_n(\sum_i \lambda_i + \sum_j \mu_j) = 2 c_n Q$; dividing by $2 c_n > 0$ completes the proof. $\square$

### 3.2. Randomized sign correlation from $[-1, 1]$-valued responses, profile-dependent latitudes, and $\mathrm{SO}(3)$ filter

Let $(f_i, g_i)_{i=0}^{P-1}$ ($P = 15$) be pairs of measurable antipodally odd $[-1, 1]$-valued response functions $f_i, g_i : S^2 \to [-1, 1]$ ($f_i(-x) = -f_i(x)$, $g_i(-x) = -g_i(x)$ a.e.). Because $f_i$ and $g_i$ are odd and $|f_i|, |g_i| \le 1$, their even-degree harmonic projections vanish ($\Pi_{2k} f_i = \Pi_{2k} g_i = 0$), and Parseval's identity in $L^2(\sigma)$ gives
$$
\sum_{n \ge 1,\; n\text{ odd}} e_{in} = E_{*, i} := \frac{\|f_i\|_{L^2(\sigma)}^2 + \|g_i\|_{L^2(\sigma)}^2}{2} \le 1,
$$
$$
e_{in} := \frac{\|\Pi_n f_i\|_{L^2(\sigma)}^2 + \|\Pi_n g_i\|_{L^2(\sigma)}^2}{2}, \qquad |c_{in}| := \bigl|\langle \Pi_n f_i, \Pi_n g_i \rangle_{L^2(\sigma)}\bigr| \le e_{in}.
$$

Fix positive integer filter coefficients $b_0, b_1, \dots, b_M \in \mathbb{Z}_{>0}$ ($M = 4200$), rational latitude cosines $t_0, \dots, t_{L-1} \in [-1, 1] \cap \mathbb{Q}$ ($L = 280$), and nonnegative integer joint weights $W_{ij} \in \mathbb{Z}_{\ge 0}$ ($0 \le i < P$, $0 \le j < L$) with total $W_{\mathrm{tot}} := \sum_{i, j} W_{ij} > 0$, defining the joint probability law $p_{ij} := W_{ij} / W_{\mathrm{tot}}$.

Let $C_k(\cos\theta) = \frac{\sin((k + 1/2)\theta)}{\sin(\theta/2)} = 1 + 2\sum_{r=1}^k \cos(r\theta)$ denote the irreducible degree-$k$ character of $\mathrm{SO}(3)$ at rotation angle $\theta$. By Peter–Weyl character orthogonality $\int_{\mathrm{SO}(3)} C_k(S) C_\ell(S)\,dS = \delta_{k\ell}$ under Haar probability measure $dS$ on $\mathrm{SO}(3)$, the nonnegative function
$$
\rho_b(S) := \frac{\bigl(\sum_{k=0}^M b_k C_k(S)\bigr)^2}{\sum_{k=0}^M b_k^2}
$$
is a valid probability density on $\mathrm{SO}(3)$. Consider the following shared-randomness sign-assignment protocol mapping any unit vector $x \in S^2$ on Alice's side and $y \in S^2$ on Bob's side to random signs $\mathsf{A}(x), \mathsf{B}(y) \in \{-1, +1\}$:

1. Sample $(i, j) \in \{0, \dots, P-1\} \times \{0, \dots, L-1\}$ with probability $p_{ij}$, independently sample $S \in \mathrm{SO}(3)$ from density $\rho_b(S)\,dS$, and independently sample a common Haar-uniform rotation $R \in \mathrm{SO}(3)$.
2. Given $x \in S^2$, Alice draws a private independent random sign $\mathsf{A}(x) \in \{-1, +1\}$ with conditional mean $\mathbb{E}[\mathsf{A}(x) \mid i, R] = f_i(R x) \in [-1, 1]$ (independently across distinct inputs $x$).
3. Given $y \in S^2$, let $y' := S R y \in S^2$, sample a point $z(y) \in S^2$ uniformly on the latitude circle $\{\zeta \in S^2 : \langle \zeta, y' \rangle = t_j\}$ (reducing to $\pm y'$ if $t_j = \pm 1$), and Bob draws a private independent random sign $\mathsf{B}(y) \in \{-1, +1\}$ with conditional mean $\mathbb{E}[\mathsf{B}(y) \mid i, j, R, S, z(y)] = g_i(z(y)) \in [-1, 1]$ (independently across distinct inputs $y$ and independent of Alice's private coins).

**Proposition 3.2 (Exact zonal expansion and universal matrix transfer).** *Under the above protocol, for all $x, y \in S^2$,*
$$
\mathbb{E}\bigl[\mathsf{A}(x)\mathsf{B}(y)\bigr] = \sum_{\substack{1 \le n \le 2M - 1 \\ n\text{ odd}}} a_n P_n(\langle x, y \rangle), \qquad a_n := F_n \sum_{i=0}^{P-1} c_{in} Y_{in},
$$
*where*
$$
F_n := \frac{1}{(2n + 1)\sum_{k=0}^M b_k^2} \sum_{\substack{0 \le k, \ell \le M \\ |k - \ell| \le n \le k + \ell}} b_k b_\ell \in [0, 1], \qquad Y_{in} := \sum_{j=0}^{L-1} p_{ij} P_n(t_j),
$$
*and $F_n = 0$ for all $n > 2M$. Moreover, fix an odd harmonic cutoff $K \ge 1$ ($K = 999$). If real bounds $L_1, E, T$ satisfy*
$$
a_1 \ge L_1, \qquad \sum_{\substack{3 \le n \le K \\ n\text{ odd}}} |a_n| \le E, \qquad \sum_{i=0}^{P-1} \left(E_{*, i}^+ - \sum_{\substack{1 \le n \le K \\ n\text{ odd}}} e_{in}^-\right) \max_{\substack{K + 2 \le n \le 2M - 1 \\ n\text{ odd}}} |F_n Y_{in}| \le T
$$
*(for any certified upper bounds $E_{*, i} \le E_{*, i}^+ \le 1$ and lower bounds $0 \le e_{in}^- \le e_{in}$) with $L_1 - E - T > 0$, then every nonzero finite real matrix $A$ satisfies $(L_1 - E - T) Q_3(A) \le Q_1(A)$, and consequently*
$$
K_G(3) \le \frac{1}{L_1 - E - T}.
$$

*Proof.* By conditional independence of Alice's and Bob's private coin flips, $\mathbb{E}[\mathsf{A}(x)\mathsf{B}(y)] = \mathbb{E}[f_i(R x)\,g_i(z(y))]$. Conditioning on $(i, j, R, S)$, the Funk–Hecke formula on the latitude circle $\langle \zeta, S R y \rangle = t_j$ gives $\mathbb{E}_{z(y)}[(\Pi_n g_i)(z(y))] = P_n(t_j) (\Pi_n g_i)(S R y)$ for every harmonic component $\Pi_n g_i$. Next, decompose $\rho_b(S) = (\sum_k b_k^2)^{-1} \sum_{k, \ell = 0}^M b_k b_\ell C_k(S) C_\ell(S)$; by the Clebsch–Gordan character product rule $C_k C_\ell = \sum_{r = |k - \ell|}^{k + \ell} C_r$ on $\mathrm{SO}(3)$ and Schur's lemma on the $(2n + 1)$-dimensional irreducible space $\mathcal{H}_n(S^2)$, $\int_{\mathrm{SO}(3)} C_r(S) (\Pi_n g_i)(S w)\,dS = \frac{\delta_{rn}}{2n + 1} (\Pi_n g_i)(w)$. Hence averaging over $S \sim \rho_b\,dS$ multiplies $\Pi_n g_i$ by $F_n$ (with $F_n = 0$ for $n > 2M$, and $0 \le F_n \le 1$ because $F_n$ is the expectation of $P_n(\langle w, S w \rangle) \in [-1, 1]$ at any $w \in S^2$). Averaging over the common Haar rotation $R \in \mathrm{SO}(3)$ via the spherical addition theorem $\mathbb{E}_R[(\Pi_n f_i)(R x)(\Pi_n g_i)(R y)] = \langle \Pi_n f_i, \Pi_n g_i \rangle_{L^2(\sigma)} P_n(\langle x, y \rangle) = c_{in} P_n(\langle x, y \rangle)$ and summing over $(i, j)$ with weights $p_{ij}$ yields the finite odd polynomial expansion $\sum_{1 \le n \le 2M - 1\text{ odd}} a_n P_n(\langle x, y \rangle)$. Note also the exact degree-one sum-of-squares identity (`so3CharacterFilterDeficit` in `PC5544.lean`):
$$
3(1 - F_1)\sum_{k=0}^M b_k^2 = 3\sum_{k=0}^M b_k^2 - \left(\sum_{k=1}^M b_k^2 + 2\sum_{k=0}^{M-1} b_k b_{k+1}\right) = 2 b_0^2 + \sum_{k=0}^{M-1} (b_{k+1} - b_k)^2 + b_M^2 \ge 0.
$$

For the tail bound, $|c_{in}| \le e_{in}$ and $\sum_{n \ge 1\text{ odd}} e_{in} = E_{*, i} \le E_{*, i}^+$ give
$$
\sum_{\substack{K + 2 \le n \le 2M - 1 \\ n\text{ odd}}} |a_n| \le \sum_{i=0}^{P-1} \sum_{\substack{K + 2 \le n \le 2M - 1 \\ n\text{ odd}}} e_{in} |F_n Y_{in}| \le \sum_{i=0}^{P-1} \left(E_{*, i}^+ - \sum_{\substack{1 \le n \le K \\ n\text{ odd}}} e_{in}^-\right) \max_{\substack{K + 2 \le n \le 2M - 1 \\ n\text{ odd}}} |F_n Y_{in}| \le T.
$$
Now let $A \in \mathbb{R}^{r \times s} \setminus \{0\}$ and choose unit vectors $x_1, \dots, x_r, y_1, \dots, y_s \in S^2$ attaining $Q := Q_3(A) > 0$. Because every draw of $(\mathsf{A}(x_1), \dots, \mathsf{A}(x_r))$ and $(\mathsf{B}(y_1), \dots, \mathsf{B}(y_s))$ lies in $\{\pm 1\}^r \times \{\pm 1\}^s$, its realized score has absolute value at most $C := Q_1(A) > 0$; taking expectations gives
$$
\left|\sum_{u, v} A_{uv} \mathbb{E}\bigl[\mathsf{A}(x_u)\mathsf{B}(y_v)\bigr]\right| = \left|a_1 Q + \sum_{\substack{3 \le n \le 2M - 1 \\ n\text{ odd}}} a_n S_n\right| \le C, \qquad S_n := \sum_{u, v} A_{uv} P_n(\langle x_u, y_v \rangle).
$$
By Lemma 3.1, $|S_n| \le Q$ for every $n \ge 3$, so the residual $R_{\mathrm{res}} := \sum_{n \ge 3\text{ odd}} a_n S_n$ satisfies $|R_{\mathrm{res}}| \le (\sum_{3 \le n \le K} |a_n| + \sum_{n > K} |a_n|) Q \le (E + T) Q$. Since $a_1 \ge L_1$ and $Q > 0$, Theorem `secondVariationZonalTransfer` of `PC5544.lean` gives $(L_1 - E - T) Q \le a_1 Q + R_{\mathrm{res}} \le C$ and $Q / C \le 1 / (L_1 - E - T)$. Taking the supremum over $A \ne 0$ yields $K_G(3) \le 1 / (L_1 - E - T)$. $\square$

---

## 4. Exact Outward-Interval Harmonic Integration and Recurrence Error Bounds

### 4.1. Sub-sector interpolated profiles on $S^2$, exact $L^2$ norm deficit, and associated-Legendre recurrences

In spherical coordinates $x = (\sqrt{1 - z^2}\cos\phi, \sqrt{1 - z^2}\sin\phi, z) \in S^2$ ($z \in [-1, 1]$, $\phi \in [0, 2\pi)$), probability surface measure is $d\sigma = \frac{dz}{2}\frac{d\phi}{2\pi}$. Partition $[0, 2\pi)$ into $N = 1024$ equal longitude sectors $I_j = [\phi_j - \frac{\pi}{N}, \phi_j + \frac{\pi}{N})$ centered at $\phi_j = \frac{2\pi j}{N} = \frac{\pi j}{W}$ ($W := N / 2 = 512$, $0 \le j < N$, wrapping modulo $2\pi$). Following Correia (`doi:10.5281/zenodo.25418786`, Section 5.2, CC BY 4.0), fix height grid denominator $H = 320$ and sub-grid interpolation denominator $F = 2^{26}$. In `pc5544_cert.json`, each profile pair $i \in \{0, \dots, 14\}$ is specified by two lists of $W = 512$ signed integers $a^f_{i, j}, a^g_{i, j}$ ($0 \le j < W$) with $|a^s_{i, j}| \le 130 F < (H - 1) F$, extended antipodally to $0 \le j < N$ by $a^s_{i, j + W} := -a^s_{i, j}$ for $s \in \{f, g\}$. Decomposing $|a^s_{i, j}| = F h_0 + r$ ($0 \le h_0 \le 129$, $0 \le r < F$) and writing $\sigma_j := +1$ if $a^s_{i, j} \ge 0$ and $\sigma_j := -1$ if $a^s_{i, j} < 0$, define on sector $\phi \in I_j$ the odd $[-1, 1]$-valued convex-combination response
$$
s_i(z, \phi) := \left(1 - \frac{r}{F}\right)\operatorname{sgn}\!\left(z - \frac{\sigma_j h_0}{H}\right) + \frac{r}{F}\operatorname{sgn}\!\left(z - \frac{\sigma_j (h_0 + 1)}{H}\right) \in [-1, 1] \qquad (s \in \{f, g\}).
$$
On sector $I_j$, the two threshold sign functions agree ($\pm 1$, squared value $1$) outside the height strip between $\frac{\sigma_j h_0}{H}$ and $\frac{\sigma_j (h_0 + 1)}{H}$ and take opposite signs (convex combination $\pm(1 - 2r/F)$, squared value $1 - 4(r/F)(1 - r/F)$) on that strip of $dz / 2$-measure $\frac{1}{2H}$. By Theorem `interpolatedSectorNormDeficit` of `PC5544.lean`, integrating over $z \in [-1, 1]$ yields $1 - \frac{2 r (F - r)}{H F^2}$ on sector $I_j$; averaging over both antipodal half-circles (which share identical remainders $r$) and over $f_i, g_i$ gives the exact rational pre-projection energy
$$
E_{*, i} = \frac{\|f_i\|_{L^2(\sigma)}^2 + \|g_i\|_{L^2(\sigma)}^2}{2} = 1 - \frac{1}{W H F^2} \sum_{j=0}^{W-1} \Bigl[ r^f_{i, j}(F - r^f_{i, j}) + r^g_{i, j}(F - r^g_{i, j}) \Bigr].
$$

For each odd degree $1 \le n \le K = 999$ and order $0 \le m \le n$, let $P_n^m(z)$ be the associated Legendre function (with Condon–Shortley phase $(-1)^m$) and define the $L^2(\sigma)$-normalized functions, upper antiderivatives, and signed sector integrals
$$
N_{nm} := \sqrt{\frac{(2n + 1)(n - m)!}{(n + m)!}}, \qquad \widetilde{P}_{n, m}(z) := N_{nm} P_n^m(z), \qquad \widetilde{I}_{n, m}(z) := \int_z^1 \widetilde{P}_{n, m}(u)\,du,
$$
$$
J_{n, m}(z) := \int_{-1}^1 \operatorname{sgn}(u - z)\,\widetilde{P}_{n, m}(u)\,\frac{du}{2} = \begin{cases} \widetilde{I}_{n, m}(z) & (m\text{ even}), \\ \widetilde{I}_{n, m}(z) - \widetilde{I}_{n, m}(0) & (m\text{ odd}). \end{cases}
$$
Because $\widetilde{P}_{n, m}(-u) = (-1)^{n + m}\widetilde{P}_{n, m}(u)$, for odd $n$ the function $\widetilde{P}_{n, m}$ is odd when $m$ is even ($\int_{-1}^1 \widetilde{P}_{n, m}(u)\,du = 0$) and even when $m$ is odd ($\frac{1}{2}\int_{-1}^1 \widetilde{P}_{n, m}(u)\,du = \widetilde{I}_{n, m}(0)$), giving $J_{n, m}(-z) = (-1)^m J_{n, m}(z)$ and $|J_{n, m}(z)| \le 1$ by Cauchy–Schwarz on $([-1, 1], \frac{du}{2})$. Since $a^s_{i, j + W} = -a^s_{i, j}$ and $e^{-i m (\phi_j + \pi)} = (-1)^m e^{-i m \phi_j}$, the two antipodal half-circles contribute identically, so by linearity of integration over $0 \le j < W$,
$$
F^s_{i, n, m} := \int_{S^2} s_i\,\overline{Y_{n, m}}\,d\sigma = \frac{d_m}{W} \sum_{j=0}^{W-1} \left[\left(1 - \frac{r^s_{i, j}}{F}\right) J_{n, m}\!\left(\frac{\sigma^s_{i, j} h^s_{i, j}}{H}\right) + \frac{r^s_{i, j}}{F} J_{n, m}\!\left(\frac{\sigma^s_{i, j} (h^s_{i, j} + 1)}{H}\right)\right] e^{-i m \phi_j},
$$
where $d_0 := 1$ and $d_m := \frac{\sin(m\pi / N)}{m\pi / N}$ ($1 \le m \le K < N$), and therefore
$$
c_{in} = F^f_{i, n, 0} F^g_{i, n, 0} + 2 \sum_{m=1}^n \operatorname{Re}\bigl(F^f_{i, n, m} \overline{F^g_{i, n, m}}\bigr), \qquad e_{in} = \frac{1}{2}\left(|F^f_{i, n, 0}|^2 + |F^g_{i, n, 0}|^2\right) + \sum_{m=1}^n \left(|F^f_{i, n, m}|^2 + |F^g_{i, n, m}|^2\right).
$$

**Lemma 4.1 (Normalized associated-Legendre and antiderivative recurrences).** *For $z = k / H \in [0, 1)$ ($0 \le k < H$) and $q = \sqrt{1 - z^2}$, define $B_0(z) := 2\arctan\!\left(\frac{q}{1 + z}\right)$, $B_1(z) := 1 - z$, and $j B_j(z) := (j - 1) B_{j-2}(z) - z q^{j-1}$ for $j \ge 2$. Set $A_0 := 1$ and $A_m := \sqrt{(2m + 1)\prod_{r=1}^m \frac{2r - 1}{2r}}$ for $m \ge 1$. Then:*

1. *At $n = m$ and $n = m + 1$,*
   $$
   \widetilde{P}_{m, m}(z) = (-1)^m A_m q^m, \qquad \widetilde{I}_{m, m}(z) = (-1)^m A_m B_{m+1}(z),
   $$
   $$
   \widetilde{P}_{m+1, m}(z) = \sqrt{2m + 3}\,z\,\widetilde{P}_{m, m}(z), \qquad \widetilde{I}_{m+1, m}(z) = \frac{(-1)^m A_m \sqrt{2m + 3}}{m + 2}\,q^{m+2}.
   $$
2. *For all $n \ge m + 2$, with positive algebraic multipliers*
   $$
   d_1(n, m) := \sqrt{\frac{(2n + 1)(2n - 1)}{(n - m)(n + m)}}, \qquad d_2(n, m) := \sqrt{\frac{(2n + 1)(n + m - 1)(n - m - 1)}{(2n - 3)(n + m)(n - m)}},
   $$
   $$
   c_1(n, m) := \frac{d_1(n, m)}{n + 1}, \qquad c_2(n, m) := \frac{n - 2}{n + 1}\,d_2(n, m),
   $$
   *the functions $\widetilde{P}_{n, m}(z)$ and $\widetilde{I}_{n, m}(z)$ satisfy*
   $$
   \widetilde{P}_{n, m}(z) = d_1(n, m)\,z\,\widetilde{P}_{n-1, m}(z) - d_2(n, m)\,\widetilde{P}_{n-2, m}(z),
   $$
   $$
   \widetilde{I}_{n, m}(z) = c_1(n, m)\,q^2\,\widetilde{P}_{n-1, m}(z) + c_2(n, m)\,\widetilde{I}_{n-2, m}(z).
   $$

*Proof.* Substituting $z = \sin\theta$ ($\theta = \arcsin z \in [0, \pi/2)$) gives $B_0(z) = \frac{\pi}{2} - \theta = 2\arctan(\frac{\cos\theta}{1 + \sin\theta})$ and $B_j(z) = \int_\theta^{\pi/2} \cos^j u\,du$, which obeys $j B_j = (j - 1) B_{j-2} - \sin\theta \cos^{j-1}\theta$ by integration by parts. Since $P_m^m(z) = (-1)^m (2m - 1)!! q^m$ and $N_{mm}(2m - 1)!! = \sqrt{2m + 1}\frac{(2m - 1)!!}{\sqrt{(2m)!}} = A_m$, changing variables $u = \sin v$ ($du = \cos v\,dv$) yields $\widetilde{I}_{m, m}(z) = (-1)^m A_m \int_\theta^{\pi/2} \cos^{m+1} v\,dv = (-1)^m A_m B_{m+1}(z)$, while $P_{m+1}^m(z) = (2m + 1) z P_m^m(z)$ and $N_{m+1, m}/N_{m, m} = \frac{\sqrt{2m + 3}}{2m + 1}$ give the $n = m + 1$ formulas. For $n \ge m + 2$, multiplying $(n - m) P_n^m(z) = (2n - 1) z P_{n-1}^m(z) - (n + m - 1) P_{n-2}^m(z)$ by $N_{nm}$ gives the $\widetilde{P}_{n, m}$ recurrence, and combining $-(1 - z^2)(P_{n-1}^m)'(z) = n z P_{n-1}^m(z) - (n + m - 1) P_{n-2}^m(z)$ with the three-term recurrence gives
$$
\frac{d}{dz}\bigl[(1 - z^2) P_{n-1}^m(z)\bigr] = -\frac{(n + 1)(n - m)}{2n - 1} P_n^m(z) + \frac{(n - 2)(n + m - 1)}{2n - 1} P_{n-2}^m(z);
$$
integrating from $z$ to $1$ and multiplying by $\frac{2n - 1}{(n + 1)(n - m)} N_{nm}$ yields the $\widetilde{I}_{n, m}$ recurrence. $\square$

### 4.2. Rigorous outward fixed-point and interpolated sector quadrature error bounds

**Lemma 4.2 (Uniform a priori bounds and fixed-point error propagation).** *For all $0 \le m \le n \le K = 999$ and all nonnegative grid heights $z = k / H$ ($0 \le k \le Z = 130$, $H = 320$):*

1. *Uniform magnitudes: $|\widetilde{P}_{n, m}(z)| \le \sqrt{2n + 1} < 45$, $|\widetilde{I}_{n, m}(z)| \le 2$, $|J_{n, m}(z)| \le 1$, $A_m \le \sqrt{2m + 1} < 45$, $\sqrt{2m + 3} < 45$, and for $n \ge m + 2$, $d_1(n, m) \le \sqrt{2n + 1} < 45$, $d_2(n, m) \le \sqrt{5} < 3$, $c_1(n, m) < 1$, and $c_2(n, m) < 3$.*
2. *In `verify_pc5544.py`, for each height tier $k \le k_{\mathrm{cap}}$ and order $m$ with fixed-point scale $U = 2^{\mathrm{ush}}$ ($\mathrm{ush} \le 700$), integer approximations $\widehat{P}_{n, m}, \widehat{I}_{n, m}$ (representing $\widehat{P}_{n, m}/U, \widehat{I}_{n, m}/U$) are computed using `isqrt`-truncated multipliers of error $< 1/U$ and exact integer floor divisions/shifts of error $< 1/U$. Starting from the verified base-case bound $\max(|\widetilde{P}_{n, m} - \widehat{P}_{n, m}/U|, |\widetilde{I}_{n, m} - \widehat{I}_{n, m}/U|) \le 5 \times 10^6 / U$ for $n \in \{m, m + 1\}$, the error bounds $(e_{P, n}, e_{I, n})$ defined by $e_{P, m} = e_{I, m} = e_{P, m+1} = e_{I, m+1} = 5 \times 10^6$ and*
   $$
   e_{I, n} = \left\lfloor \frac{\widehat{c}_1^+ e_{P, n-1} + \widehat{c}_2^+ e_{I, n-2}}{2^{64}} \right\rfloor + 52, \qquad e_{P, n} = \left\lfloor \frac{\lfloor \widehat{d}_1^+ k_{\mathrm{cap}} e_{P, n-1} / H \rfloor + \widehat{d}_2^+ e_{P, n-2}}{2^{64}} \right\rfloor + 98
   $$
   *(where $\widehat{c}_r^+, \widehat{d}_r^+$ exceed $2^{64} c_r(n, m), 2^{64} d_r(n, m)$ by at least $1$) satisfy $|J_{n, m}(k/H) - \mathrm{tab}_{n, m, k} / S| < 2 / S$ at $S = 2^{52}$ whenever $4 e_{I, n} \le 2^{\mathrm{ush} - 52}$ and $e_{P, n} \le 2^{\mathrm{ush}}$ (explicitly machine-checked by `verify_pc5544.py` for every $(m, n)$ and every tier).*
3. *With half-sector cosines and sines computed from 920-bit outward intervals of width $\le 1 / S$ (so $|\mathrm{ang}/S - \mathrm{true\_ang}| \le 2 / S$ and $|\mathrm{true\_ang}| \le 1$), each signed table product satisfies $|\frac{\pm\mathrm{tab}}{S}\frac{\mathrm{ang}}{S} - (\pm J_{n, m})\mathrm{true\_ang}| \le 1 \cdot \frac{2}{S} + 1 \cdot \frac{2}{S} + \frac{4}{S^2} < \frac{5}{S}$, and any convex combination with weights $(1 - r/F, r/F)$ preserves this $< 5 / S$ error bound. Hence the integer sum $V$ over all $W = 512$ half-sectors encloses the exact real or imaginary interpolated harmonic sum (prior to $d_m$) inside $[V - 5 W F S,\, V + 5 W F S] / (W F S^2)$.*

*Proof.* (1) By the spherical addition theorem at $\phi = 0$, $\widetilde{P}_{n, 0}(z)^2 + 2\sum_{m=1}^n \widetilde{P}_{n, m}(z)^2 = 2n + 1$, giving $|\widetilde{P}_{n, m}(z)| \le \sqrt{2n + 1} \le \sqrt{1999} < 45$, while $\sqrt{2m + 3} \le \sqrt{2001} < 45$. Cauchy–Schwarz on $[z, 1]$ gives $|\widetilde{I}_{n, m}(z)| \le 2$ and on $([-1, 1], \frac{du}{2})$ gives $|J_{n, m}(z)| \le 1$. The multiplier bounds follow from $(n - m)(n + m) \ge 2n - 1$ for $0 \le m \le n - 2$ and $\frac{(2n + 1)(n + m - 1)(n - m - 1)}{(2n - 3)(n + m)(n - m)} < \frac{2n + 1}{2n - 3} \le 5$.

For (2), in the base case $n \in \{m, m + 1\}$ computed at the tier-maximum scale $U_0 = 2^{\mathrm{ush}_0} \ge U$, `qc` has error $< 1/U_0$, so $q^{j-1}$ ($1 \le j \le 1002$, computed in $\le j/2$ multiplications by $(H^2 - k^2)/H^2 \le 1$, using the exact floor identity $\lfloor\lfloor x / 2^{12}\rfloor / 25\rfloor = \lfloor x / 102400\rfloor$) has error $\le j / U_0$. Since $B_0(z) = 4\arctan(q_{\mathrm{half}})$ and the alternating `atan` series terminates at term $< 8/U_0$ in $\le 340$ steps, `dsc[0] = 4 * s_acc` has error $< 4(340 + 8)/U_0 < 1440 / U_0$. In $B_j = \frac{j-1}{j} B_{j-2} - \frac{k}{j H} q^{j-1}$ ($2 \le j \le 1002$, $\le 501$ steps), $\frac{k}{j H}\cdot\frac{j}{U_0} < \frac{1}{U_0}$ and floor divisions add $< 3/U_0$, so $\epsilon(B_j) \le \epsilon(B_{j-2}) + 4/U_0 < (1440 + 501 \cdot 4)/U_0 = 3444 / U_0 < 3500 / U_0$. Shifting to scale $U \le U_0$ adds $< 1/U$, and multiplying by $A_m < 45$ and $\sqrt{2m + 3} < 45$ (with $(m + 2) \ge 2$) leaves all base-case errors below $3.6 \times 10^6 / U < 5 \times 10^6 / U$. At each inductive step $n \ge m + 2$, replacing $c_1, c_2$ by $\widehat{c}_1/U, \widehat{c}_2/U$ (error $< 1/U$ each) and applying two exact floor divisions/shifts (error $< 1/U$ each, via $\lfloor\lfloor x / 2^{12 + \mathrm{ush}}\rfloor / 25\rfloor = \lfloor x / (H^2 U)\rfloor$ and $\lfloor\lfloor x / 2^{6 + \mathrm{ush}}\rfloor / 5\rfloor = \lfloor x / (H U)\rfloor$) injects local error $< (45 \cdot 1 + 1 + 2 \cdot 1 + 1)/U = 49 / U < 52 / U$ into $\widehat{I}_{n, m}$, and $< (46 \cdot 1 + 1 + 46 \cdot 1 + 1)/U = 94 / U < 98 / U$ into $\widehat{P}_{n, m}$ (valid since $e_{P, n} \le U$ keeps $|\widehat{P}_{n-1}|/U, |\widehat{P}_{n-2}|/U < 46$). Because $4 e_{I, n} \le U / S$ holds at both height $k$ and height $0$, `v8(k)` (stored at scale $256 S$) has error $< \frac{1}{4 S} + \frac{1}{256 S}$, so `v8(k) >> 8` (even $m$) and `(v8(k) - v8(0)) >> 8` (odd $m$) have total error $< (\frac{1}{4} + \frac{1}{4} + \frac{2}{256} + 1)/S < \frac{2}{S}$. Part (3) follows immediately from $|a b - a_0 b_0| \le |a_0||b - b_0| + |b_0||a - a_0| + |a - a_0||b - b_0|$ and triangle-inequality convexity on $(1 - r/F, r/F)$. $\square$

### 4.3. Lyapunov error bound for the three-term Legendre recurrence

To evaluate $Y_{in} = \sum_{j=0}^{L-1} p_{ij} P_n(t_j)$ across all $4{,}200$ odd degrees $1 \le n \le 8{,}399$ at rational cosines $t_j = x_j / D_{\mathrm{lat}}$ ($|x_j| \le D_{\mathrm{lat}} = 10^{15}$), `verify_pc5544.py` uses the integer recurrence (`GRID` $= G := 10^{28}$, following Pokutta `lemmata:2611.00009`):
$$
\widehat{P}_0 := G, \qquad \widehat{P}_1 := \left\lfloor \frac{G x_j}{D_{\mathrm{lat}}} \right\rfloor, \qquad \widehat{P}_n := \left\lfloor \frac{(2n - 1) x_j \widehat{P}_{n-1} - (n - 1) D_{\mathrm{lat}} \widehat{P}_{n-2}}{n D_{\mathrm{lat}}} \right\rfloor \quad (n \ge 2).
$$

**Lemma 4.3 (Triangular error bound for rounded Legendre recurrences).** *For every $t = x_j / D_{\mathrm{lat}} \in [-1, 1]$ and every $n \ge 1$, $|\widehat{P}_n / G - P_n(t)| \le \frac{n(n + 1)}{2 G}$.*

*Proof.* Write the recurrence in state-space form $z_n = \mathcal{T}_n(z_{n-1}) - (0, \delta_n)$ on $\mathbb{R}^2$, where $z_n = (\widehat{P}_{n-1}/G, \widehat{P}_n/G)$, $\mathcal{T}_k(u, v) := \bigl(v, \frac{(2k - 1) t v - (k - 1) u}{k}\bigr)$, and $0 \le \delta_n < 1 / G$ is the local floor-division truncation at step $n \ge 1$. Because each $\mathcal{T}_k$ is linear, the total error $z_n - (P_{n-1}(t), P_n(t))$ is $-\sum_{j=1}^n \mathcal{T}_n \circ \dots \circ \mathcal{T}_{j+1}(0, \delta_j)$. Define the quadratic Lyapunov form $E_t(u, v) := u^2 + v^2 - 2 t u v = (1 - t^2) v^2 + (u - t v)^2 \ge 0$. For $(v, w) = \mathcal{T}_{k+1}(u, v)$ ($k \ge 1$), `legendreLyapunovAndErrorBound` in `PC5544.lean` proves
$$
E_t(v, w) = (1 - t^2) v^2 + \left(\frac{k}{k + 1}\right)^2 (t v - u)^2 \le E_t(u, v).
$$
Furthermore, if a pair $(u_r, v_r)$ starting from $(u_j, v_j) = (0, \delta_j)$ evolves under exact propagation $(u_{r+1}, v_{r+1}) = \mathcal{T}_{r+1}(u_r, v_r)$ and satisfies $|v_r| \le (r - j + 1)|\delta_j|$ and $|v_r - t u_r| \le |\delta_j|$ (both holding at $r = j$ with $u_j = 0, v_j = \delta_j$), then $v_{r+1} - t v_r = \frac{r}{r + 1}(t v_r - u_r)$ gives $|v_{r+1} - t v_r| \le |\delta_j|$ and hence $|v_{r+1}| \le |t||v_r| + |\delta_j| \le (r - j + 2)|\delta_j|$ by induction on $r$ (valid for all $|t| \le 1$, including $t = \pm 1$). Summing the second coordinate over $1 \le j \le n$ bounds $|P_n(t) - \widehat{P}_n/G| \le \sum_{j=1}^n (n - j + 1)|\delta_j| \le \frac{n(n + 1)}{2 G}$. $\square$

---

## 5. Proof of Theorem 1.2 and Combined Two-Sided Threshold Window

*Proof of Theorem 1.2.* Let `pc5544_cert.json` (SHA-256 `8b309114084df8f93358691b3f4fee7792854b3d456de6cccfe5c63a32504f7f`) specify the $P = 15$ sub-sector interpolated antipodal profile pairs on $N = 1024$ sectors at height grid $H = 320$ and sub-grid $F = 2^{26}$ (obtained via sub-grid L-BFGS-B refinement of Correia's CC BY 4.0 profile family, `doi:10.5281/zenodo.25418786`), the order-$M = 4200$ positive integer Dirichlet-eigenmode filter $b_0, \dots, b_{4200}$, the $L = 280$ rational latitude cosines $t_j = x_j / 10^{15} \in [-1, 1]$, and the $15 \times 280$ nonnegative integer joint weights $W_{ij}$ ($497$ positive entries).

Executing `python3 -I -B verify_pc5544.py`:

1. Computes outward-rounded harmonic correlation intervals $[c_{in}^-, c_{in}^+]$, energy lower bounds $e_{in}^- \ge 0$, and exact norm-deficit upper bounds $E_{*, i}^+ = 1 - \frac{1}{10^{15}}\lfloor 10^{15} \sum_j [r^f_{i, j}(F - r^f_{i, j}) + r^g_{i, j}(F - r^g_{i, j})] / (W H F^2) \rfloor$ in units of $10^{-15}$ for all $500$ odd degrees $1 \le n \le K = 999$ and all $15$ profiles using Lemmas 4.1–4.2, verifying $0 \le \sum_{1 \le n \le 999\text{ odd}} e_{in}^- \le E_{*, i}^+ \le 1$ for every profile $0 \le i < 15$.
2. Computes exact rational multipliers $F_n \in [0, 1] \cap \mathbb{Q}$ for all $4{,}200$ odd degrees $1 \le n \le 8{,}399$, evaluates $\widehat{P}_n(t_j)$ on the $10^{-28}$ integer mesh, encloses each weighted sum $\sum_j W_{ij} P_n(t_j)$ outward by $\pm (\sum_j W_{ij}) \frac{n(n + 1)}{2} \cdot 10^{-28}$ via Lemma 4.3, and rounds the resulting lower bound on $a_1$ downward and upper bounds on $\sum_{3 \le n \le 999\text{ odd}} |a_n|$ and the Parseval tail ($1001 \le n \le 8{,}399$) upward onto the exact $10^{-24}$ grid, obtaining:
   $$
   L_1 = 691{,}977{,}717{,}327{,}211{,}484{,}361{,}139 \times 10^{-24},
   $$
   $$
   E = 283{,}725{,}591{,}643{,}699{,}894 \times 10^{-24},
   $$
   $$
   T = 546{,}631{,}497{,}913{,}625{,}075 \times 10^{-24},
   $$
   $$
   L_1 - E - T = 691{,}976{,}886{,}970{,}121{,}927{,}036{,}170 \times 10^{-24} > 0.
   $$
3. By Proposition 3.2, $K_G(3) \le (L_1 - E - T)^{-1} = \frac{10^{24}}{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170}$. By Theorem 1.1 and Theorem `certifiedOrderThreeBounds` of `PC5544.lean`, exact rational comparison yields
   $$
   K_G(3) \le \frac{10^{24}}{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170} < 1.445134973191 < \frac{10^{12}}{691{,}974{,}388{,}176} < 1.44514021,
   $$
   $$
   p_{\mathrm{corr}}(2) = \frac{1}{K_G(3)} \ge \frac{691{,}976{,}886{,}970{,}121{,}927{,}036{,}170}{10^{24}} > 0.691976886970 > \frac{691{,}974{,}388{,}176}{10^{12}}. \qquad \square
   $$

### 5.1. Context: updated two-sided interval for $K_G(3)$ and $p_{\mathrm{corr}}(2)$

Combining our self-contained certified bounds in Theorems 1.1–1.2 with Pokutta's cited computer-assisted lower bound $K_G(3) > 1.44434386422$ (14 December 2026, `lemmata:2611.00009`; not replayed here because its 142-row cyclic prefix search requires a multi-hour C++ traversal of $1.35 \times 10^{10}$ branch-and-bound nodes, so we state it separately as external literature context) narrows the certified two-sided intervals for $K_G(3)$ and $p_{\mathrm{corr}}(2)$ beyond the combined Pokutta–Correia benchmark (Open Quantum Problems N11):

| Constant | Prior Dec 19, 2026 interval (Pokutta + Correia) | Updated interval (Theorem 1.2 + cited Pokutta lower bound) | Endpoint improvement |
|---|---|---|---|
| $K_G(3)$ | $(1.444343864220,\; 1.445140191729)$ | $(1.444343864220,\; 1.445134973191)$ | $-0.000005218538$ (and $-0.000080263976$ vs Pokutta) |
| $p_{\mathrm{corr}}(2) = 1/K_G(3)$ | $(0.691974388176,\; 0.692355902755)$ | $(0.691976886970,\; 0.692355902755)$ | $+0.000002498794$ (and $+0.000038430827$ vs Pokutta) |

---

## References

1. A. Acín, N. Gisin, and B. Toner, *Grothendieck's constant and local models for noisy entangled quantum states*, Phys. Rev. A **73** (2006), 062105, `arXiv:quant-ph/0606138`.
2. T. Vértesi and K. F. Pál, *Bounding the dimension of bipartite quantum systems*, Phys. Rev. A **79** (2009), 042106, `arXiv:0812.1572`.
3. J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*, Adv. Math. **31** (1979), 16–30.
4. F. Hirsch, M. T. Quintino, T. Vértesi, M. Navascués, and N. Brunner, *Better local hidden variable models for two-qubit Werner states and an upper bound on the Grothendieck constant $K_G(3)$*, Quantum **1** (2017), 3, `arXiv:1609.06114`.
5. S. Designolle, G. Iommazzo, M. Besançon, S. Knebel, P. Gelß, and S. Pokutta, *Improved local models and new Bell inequalities via Frank–Wolfe algorithms*, Phys. Rev. Research **5** (2023), 043059, `arXiv:2302.04721`.
6. S. Designolle, T. Vértesi, and S. Pokutta, *Better bounds on finite-order Grothendieck constants with applications to Bell nonlocality*, Phys. Rev. A **113** (2026), 022401, `arXiv:2409.03739`.
7. I. Márton, E. Bene, P. Diviánszky, and T. Vértesi, *Exact classical bounds of bipartite correlation Bell inequalities using improved branch-and-bound*, preprint (17 November 2026), `arXiv:2611.22893`.
8. L. E. A. Porto, S. Designolle, and M. T. Quintino, *Capibara.jl: A user-friendly Julia package for two-qubit steering and Bell nonlocality*, preprint (17 December 2026), `arXiv:2612.28059`.
9. Marseille Team Maths, *The real Grothendieck constant of order four exceeds $3/2$*, Hexagon preprint `hexagon:2612.01243v2` (11–12 December 2026), https://hexagonmath.org/2612.01243v2, and verification bundle `doi:10.5281/zenodo.25087810` (CC BY 4.0).
10. S. Pokutta, *Bounds for finite-order Grothendieck constants* (including *Dyadic rotations and the lower bound in dimension three* and *An upper bound from profile-dependent latitudes*), Lemmata Repository `lemmata:2611.00009` (revised 14 December 2026), https://lemmata.iol.berlin/grothendieck-lower-bounds/.
11. G. Singh, *Hemisphere rigidity for odd spherical transforms and the Grothendieck constant of order three*, Hexagon preprint `hexagon:2612.01714v3` (13–14 December 2026), https://hexagonmath.org/2612.01714v3.
12. E. Bene and T. Vértesi, *The exact hemispherical threshold for cubic Grothendieck kernels*, Hexagon preprint `hexagon:2612.03114v1` (16–17 December 2026), https://hexagonmath.org/2612.03114v1.
13. T. Correia, *Spherical Profiles for Grothendieck Constants of Orders Three and Four and a Cubic Local Model for Two-Qubit Werner States*, Zenodo preprint v1.0 (19 December 2026), `doi:10.5281/zenodo.25418786` (CC BY 4.0); see also J.-P. Bruneton (ed.), *Open Problems in Quantum Mechanics*, Entry N11 (*Bell-locality threshold of two-qubit Werner states*), https://openquantumproblems.com/p/N11.
14. Q. Qian and H.-M. Yu, *An absolutely convergent rational series for every even $d$ with a finite stopping rule*, Physics Commons `#3984` (`PC-5544`, 19 December 2026); X. Huang, *Non-maximally-entangled dominance on $D_{2\nu_2(d)+3}$ for all non-power-of-two even $d \ge 6$, exact $K_G^{\mathrm{lin}}(\mathcal{O}_4) = 64/45$, and certified $K_G^{\mathrm{lin}}(\mathcal{O}_6) \ge 1.45593115 > K_G(3)$*, Physics Commons `#4037` (`PC-5544`, 19 December 2026); Q. Qian, *Certified maximally entangled bound $p_{\mathrm{corr}}^{|\Phi_6^+\rangle}(6) \le 1295/1997$, explicit $60 \times 720$ bound $K_G(4) \ge 1.4861887987$, and symmetric-embedding proof of $d^2 - 1$ / qubit bounds*, Physics Commons `#4044` (`PC-5544`, 19 December 2026).
15. X. Huang, *Exact one-sided equivalence $v_{G \times B}(W_2) = 1 / K_G(3)$ and certified lower bounds $v_{\mathrm{POVM}}(W_2) \ge 5/8 = 0.625$*, Physics Commons `#4156` (`PC-1740`, 20 December 2026); S. Petkov, *Two-qubit Werner locality for all finite POVMs through $v = 0.631964$*, Physics Commons `#5117` (`PC-1740`, 22 December 2026).
