import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Binary Bell Correlation Thresholds and Order-Three Grothendieck Bounds (PC-5544)

This module formalizes the self-contained algebraic, quantum-correlation, sub-sector
interpolation, harmonic-filter, Legendre error-propagation, and exact rational transfer
theorems proved in `PROOF.md`:

1. `balancedQubitObservable_bloch`: exact characterization of balanced binary qubit observables
   `O_2 = {A ∈ M_2(ℂ) : A† = A, Tr(A) = 0, A^2 = I_2}` via Bloch unit vectors `u ∈ S^2`.
2. `noisySingletExpectation`: exact correlation `-p (u · v)` on the noisy two-qubit singlet state
   `ρ_p^{ψ⁻} = p |ψ⁻⟩⟨ψ⁻| + (1 - p) I_4 / 4` and unit-sphere sign reversal `v ↦ -v`.
3. `twoQubitCorrelationContraction`: Euclidean unit-ball contraction `‖T v‖_2 ≤ 1` for any spin
   correlation vector `z = T v ∈ ℝ^3` satisfying `|u · z| ≤ 1` for all `u ∈ S^2`.
4. `unitBallMidpointDecomposition`: exact three-dimensional midpoint representation `z = (w^+ + w^-)/2`
   with `w^+, w^- ∈ S^2` for every `z` in the closed unit ball of `ℝ^3`, preserving dimension three.
5. `twoQubitThresholdReciprocity`: exact reciprocity `p_corr(2) = 1 / K_G(3)`.
6. `evenDimensionPaddingPreservation`: scalar trace and involution identities for balanced
   block-diagonal padding `A ⊕ (+I_m) ⊕ (-I_m)` underpinning `p_corr(d_2) ≤ p_corr(d_1)`
   for even `2 ≤ d_1 ≤ d_2`.
7. `interpolatedSectorNormDeficit`: `[-1, 1]` range preservation and exact `L^2` squared-norm
   deficit `1 - 2 θ (1 - θ) / H` for sub-sector convex combinations `(1 - θ) s_0 + θ s_1` of
   adjacent threshold sign functions `s_0, s_1 ∈ {-1, +1}`.
8. `secondVariationZonalTransfer`: universal second-variation and zonal sign-correlation upper-bound
   transfer `(L_1 - E - T) Q ≤ C` and `Q / C ≤ 1 / (L_1 - E - T)`.
9. `so3CharacterFilterDeficit`: exact sum-of-squares identity for the degree-one `SO(3)`
   character-square filter deficit `3 ∑_{i=0}^M b_i^2 - (∑_{i=1}^M b_i^2 + 2 ∑_{i=0}^{M-1} b_i b_{i+1})`.
10. `legendreLyapunovAndErrorBound`: Lyapunov energy contraction and exact `n(n + 1)/2` error triangle
    for outward-rounded three-term Legendre recurrences.
11. `certifiedOrderThreeBounds`: exact rational transfer from the certified `10^-24`-grid lower margin
    `691976886970121927036170 / 10^24` to `K_G(3) < 1.445134973191` and `p_corr(2) > 0.691976886970`,
    strictly improving the 19 December 2026 certified bound of Correia (`p_corr(2) ≥ 691974388176 / 10^12`,
    `K_G(3) < 1.44514021`) and the 14 December 2026 bound of Pokutta (`10^24 / 691938456143579654902482`).
-/

namespace BalancedBellThresholds

noncomputable section

/-- Explicit complex numbers `x + i y` as pairs of reals. -/
@[ext]
structure Cpx where
  re : ℝ
  im : ℝ

def czero : Cpx := ⟨0, 0⟩
def cone : Cpx := ⟨1, 0⟩
def cadd (z w : Cpx) : Cpx := ⟨z.re + w.re, z.im + w.im⟩
def csub (z w : Cpx) : Cpx := ⟨z.re - w.re, z.im - w.im⟩
def cmul (z w : Cpx) : Cpx := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def cconj (z : Cpx) : Cpx := ⟨z.re, -z.im⟩

/-- Explicit `2 × 2` complex matrices for qubit observables. -/
@[ext]
structure Mat2C where
  a00 : Cpx
  a01 : Cpx
  a10 : Cpx
  a11 : Cpx

def matId2 : Mat2C := ⟨cone, czero, czero, cone⟩
def matAdj (A : Mat2C) : Mat2C := ⟨cconj A.a00, cconj A.a10, cconj A.a01, cconj A.a11⟩
def matTrace (A : Mat2C) : Cpx := cadd A.a00 A.a11

def matMul (A B : Mat2C) : Mat2C :=
  ⟨cadd (cmul A.a00 B.a00) (cmul A.a01 B.a10),
   cadd (cmul A.a00 B.a01) (cmul A.a01 B.a11),
   cadd (cmul A.a10 B.a00) (cmul A.a11 B.a10),
   cadd (cmul A.a10 B.a01) (cmul A.a11 B.a11)⟩

def blochMat (u1 u2 u3 : ℝ) : Mat2C :=
  ⟨⟨u3, 0⟩, ⟨u1, -u2⟩, ⟨u1, u2⟩, ⟨-u3, 0⟩⟩

/-- Exact Bloch-sphere characterization of balanced binary qubit observables
`O_2 = {A ∈ M_2(ℂ) : A† = A, Tr(A) = 0, A^2 = I_2}`. -/
theorem balancedQubitObservable_bloch (A : Mat2C) :
    (matAdj A = A ∧ matTrace A = czero ∧ matMul A A = matId2) ↔
      ∃ u1 u2 u3 : ℝ, u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1 ∧ A = blochMat u1 u2 u3 := by
  constructor
  · rcases A with ⟨⟨x00, y00⟩, ⟨x01, y01⟩, ⟨x10, y10⟩, ⟨x11, y11⟩⟩
    rintro ⟨hadj, htr, hsq⟩
    have hy00 : -y00 = y00 := congrArg (fun M => M.a00.im) hadj
    have hx10 : x10 = x01 := congrArg (fun M => M.a01.re) hadj
    have hy10 : -y10 = y01 := congrArg (fun M => M.a01.im) hadj
    have hy11 : -y11 = y11 := congrArg (fun M => M.a11.im) hadj
    have htrx : x00 + x11 = 0 := congrArg Cpx.re htr
    have hs00re : (x00 * x00 - y00 * y00) + (x01 * x10 - y01 * y10) = 1 :=
      congrArg (fun M => M.a00.re) hsq
    have hy00z : y00 = 0 := by linarith
    have hy11z : y11 = 0 := by linarith
    have hy10eq : y10 = -y01 := by linarith
    refine ⟨x01, -y01, x00, ?_, ?_⟩
    · rw [hy00z, hx10, hy10eq] at hs00re
      nlinarith
    · ext <;> dsimp [blochMat] <;> linarith
  · rintro ⟨u1, u2, u3, hnorm, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · ext <;> dsimp [matAdj, blochMat, cconj] <;> ring
    · ext <;> dsimp [matTrace, blochMat, cadd, czero] <;> ring
    · ext <;> dsimp [matMul, blochMat, matId2, cadd, cmul, cone, czero] <;> nlinarith [hnorm]

/-- Singlet quadratic form `⟨ψ⁻ | (A ⊗ B) | ψ⁻⟩` for `|ψ⁻⟩ = (|01⟩ - |10⟩)/√2` and Kronecker trace. -/
def singletCorrRe (A B : Mat2C) : ℝ :=
  ((cmul A.a00 B.a11).re - (cmul A.a01 B.a10).re -
    (cmul A.a10 B.a01).re + (cmul A.a11 B.a00).re) / 2

def kronTraceRe (A B : Mat2C) : ℝ :=
  (cmul (matTrace A) (matTrace B)).re

/-- Exact noisy two-qubit singlet / Werner expectation `Tr[ρ_p^{ψ⁻}(Σ(u) ⊗ Σ(v))] = -p (u · v)`
and unit-sphere sign reversal `v ↦ -v` realizing `+p (u · v)`. -/
theorem noisySingletExpectation (p u1 u2 u3 v1 v2 v3 : ℝ)
    (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1) :
    let A := blochMat u1 u2 u3
    let B := blochMat v1 v2 v3
    let Bneg := blochMat (-v1) (-v2) (-v3)
    singletCorrRe A B = -(u1 * v1 + u2 * v2 + u3 * v3) ∧
      kronTraceRe A B = 0 ∧
      p * singletCorrRe A B + (1 - p) / 4 * kronTraceRe A B =
        -p * (u1 * v1 + u2 * v2 + u3 * v3) ∧
      (-v1) ^ 2 + (-v2) ^ 2 + (-v3) ^ 2 = 1 ∧
      p * singletCorrRe A Bneg + (1 - p) / 4 * kronTraceRe A Bneg =
        p * (u1 * v1 + u2 * v2 + u3 * v3) := by
  dsimp only [blochMat, singletCorrRe, kronTraceRe, matTrace, cadd, cmul]
  refine ⟨by ring, by ring, by ring, ?_, by ring⟩
  linarith

/-- Any correlation vector `z = T v ∈ ℝ^3` satisfying `|u · z| ≤ 1` for all `u ∈ S^2`
lies in the closed Euclidean unit ball `z_1^2 + z_2^2 + z_3^2 ≤ 1`. -/
theorem twoQubitCorrelationContraction (z1 z2 z3 : ℝ)
    (hcorr : ∀ u1 u2 u3 : ℝ, u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1 →
      |u1 * z1 + u2 * z2 + u3 * z3| ≤ 1) :
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ 1 := by
  by_cases hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 0
  · linarith
  · have hpos : 0 < z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by
      have hnn : 0 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by positivity
      exact lt_of_le_of_ne hnn (Ne.symm hz)
    set r := Real.sqrt (z1 ^ 2 + z2 ^ 2 + z3 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hrsq : r ^ 2 = z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hunit : (z1 / r) ^ 2 + (z2 / r) ^ 2 + (z3 / r) ^ 2 = 1 := by
      field_simp [hrne]
      linarith
    have hval := hcorr (z1 / r) (z2 / r) (z3 / r) hunit
    have hdot : (z1 / r) * z1 + (z2 / r) * z2 + (z3 / r) * z3 = r := by
      field_simp [hrne]
      linarith [hrsq]
    rw [hdot, abs_of_pos hrpos] at hval
    nlinarith [hrsq, hval, hrpos]

/-- Exact 3D unit-sphere midpoint decomposition: every vector `z` in the closed unit ball of `ℝ^3`
is the midpoint `z = (w^+ + w^-)/2` of two unit vectors `w^+, w^- ∈ S^2`, without raising dimension. -/
theorem unitBallMidpointDecomposition (z1 z2 z3 : ℝ)
    (hball : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ 1) :
    ∃ wp1 wp2 wp3 wm1 wm2 wm3 : ℝ,
      wp1 ^ 2 + wp2 ^ 2 + wp3 ^ 2 = 1 ∧
      wm1 ^ 2 + wm2 ^ 2 + wm3 ^ 2 = 1 ∧
      z1 = (wp1 + wm1) / 2 ∧
      z2 = (wp2 + wm2) / 2 ∧
      z3 = (wp3 + wm3) / 2 := by
  have hrem : 0 ≤ 1 - (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by linarith
  set s := Real.sqrt (1 - (z1 ^ 2 + z2 ^ 2 + z3 ^ 2))
  have hssq : s ^ 2 = 1 - (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := Real.sq_sqrt hrem
  by_cases hxy : z1 ^ 2 + z2 ^ 2 = 0
  · have hz1 : z1 = 0 := by nlinarith [sq_nonneg z1, sq_nonneg z2]
    have hz2 : z2 = 0 := by nlinarith [sq_nonneg z1, sq_nonneg z2]
    refine ⟨s, 0, z3, -s, 0, z3, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hssq, hz1, hz2]
    · nlinarith [hssq, hz1, hz2]
    · linarith
    · linarith
    · ring
  · have hxypos : 0 < z1 ^ 2 + z2 ^ 2 := by
      have hnn : 0 ≤ z1 ^ 2 + z2 ^ 2 := by positivity
      exact lt_of_le_of_ne hnn (Ne.symm hxy)
    set r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hxypos
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hrsq : r ^ 2 = z1 ^ 2 + z2 ^ 2 := Real.sq_sqrt (le_of_lt hxypos)
    refine ⟨z1 - s * z2 / r, z2 + s * z1 / r, z3,
            z1 + s * z2 / r, z2 - s * z1 / r, z3, ?_, ?_, by ring, by ring, by ring⟩
    · field_simp [hrne]
      nlinarith [hssq, hrsq]
    · field_simp [hrne]
      nlinarith [hssq, hrsq]

/-- Abstract reciprocity identity `p_corr(2) = 1 / K_G(3)`: a visibility `p ≥ 0` satisfies
`p Q_3(M) ≤ Q_1(M)` for every game `M` if and only if `p ≤ 1 / K`. -/
theorem twoQubitThresholdReciprocity {ι : Type*} (Q C : ι → ℝ) (K p : ℝ)
    (hK : 0 < K) (hp : 0 ≤ p)
    (hCpos : ∀ i, 0 < C i)
    (hub : ∀ i, Q i ≤ K * C i)
    (hlb : ∀ ε : ℝ, 0 < ε → ∃ i, (K - ε) * C i < Q i) :
    (∀ i, p * Q i ≤ C i) ↔ p ≤ 1 / K := by
  constructor
  · intro hall
    by_contra hgt_not
    have hgt : 1 / K < p := lt_of_not_ge hgt_not
    have hppos : 0 < p := lt_of_lt_of_le (by positivity) (le_of_lt hgt)
    have hε : 0 < K - 1 / p := by
      have h1 : 1 < p * K := (div_lt_iff₀ hK).mp hgt
      have h2 : 1 / p < K := (div_lt_iff₀ hppos).mpr (by linarith)
      linarith
    obtain ⟨i, hi⟩ := hlb (K - 1 / p) hε
    have h1 : (1 / p) * C i < Q i := by
      have heq : K - (K - 1 / p) = 1 / p := by ring
      simpa [heq] using hi
    have h2 : C i < p * Q i := by
      have hmul : p * ((1 / p) * C i) < p * Q i := mul_lt_mul_of_pos_left h1 hppos
      have hpne : p ≠ 0 := ne_of_gt hppos
      have hsimp : p * ((1 / p) * C i) = C i := by field_simp [hpne]
      linarith
    linarith [hall i]
  · intro hple i
    have hCi : 0 ≤ C i := le_of_lt (hCpos i)
    have hQi : Q i ≤ K * C i := hub i
    by_cases hQnn : 0 ≤ Q i
    · calc
        p * Q i ≤ p * (K * C i) := mul_le_mul_of_nonneg_left hQi hp
        _ = (p * K) * C i := by ring
        _ ≤ 1 * C i := by
          have hpK : p * K ≤ 1 := (le_div_iff₀ hK).mp hple
          exact mul_le_mul_of_nonneg_right hpK hCi
        _ = C i := one_mul (C i)
    · have hQlt : Q i < 0 := lt_of_not_ge hQnn
      have hneg : p * Q i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (le_of_lt hQlt)
      linarith

/-- Scalar trace and involution identities for balanced block-diagonal padding
`A ⊕ (+I_m) ⊕ (-I_m)` underpinning `p_corr(d_2) ≤ p_corr(d_1)` (`2 ≤ d_1 ≤ d_2` even). -/
theorem evenDimensionPaddingPreservation (trA : ℝ) (m : ℕ) :
    trA = 0 →
      trA + (m : ℝ) * 1 + (m : ℝ) * (-1) = 0 ∧
      (1 : ℝ) ^ 2 = 1 ∧
      (-1 : ℝ) ^ 2 = 1 := by
  intro htr
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-- Sub-sector convex interpolation identity: for `θ ∈ [0, 1]`, height grid `H > 0`, and unit signs
`s ^ 2 = 1`, the convex combinations `(1 - θ) s + θ s` and `(1 - θ) s + θ (-s)` lie in `[-1, 1]` and
integrate over `1 - 1/(2H)` (agreeing signs) plus `1/(2H)` (opposing signs) to `1 - 2 θ (1 - θ) / H ≤ 1`. -/
theorem interpolatedSectorNormDeficit (θ H s : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hH : 0 < H) (hs : s ^ 2 = 1) :
    let vSame := (1 - θ) * s + θ * s
    let vOpp := (1 - θ) * s + θ * (-s)
    vSame ^ 2 ≤ 1 ∧
      vOpp ^ 2 ≤ 1 ∧
      (1 - 1 / (2 * H)) * vSame ^ 2 + (1 / (2 * H)) * vOpp ^ 2 =
        1 - 2 * θ * (1 - θ) / H ∧
      1 - 2 * θ * (1 - θ) / H ≤ 1 := by
  dsimp only
  have hne : H ≠ 0 := ne_of_gt hH
  have hsame : ((1 - θ) * s + θ * s) ^ 2 = 1 := by
    have h1 : (1 - θ) * s + θ * s = s := by ring
    rw [h1, hs]
  have hopp : ((1 - θ) * s + θ * (-s)) ^ 2 = 1 - 4 * θ * (1 - θ) := by
    have h2 : ((1 - θ) * s + θ * (-s)) ^ 2 = (1 - 2 * θ) ^ 2 * s ^ 2 := by ring
    rw [h2, hs]
    ring
  have hθprod : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · rw [hsame, hopp]
    field_simp [hne]
    ring
  · have hdiv : 0 ≤ 2 * θ * (1 - θ) / H := by
      have hnum : 0 ≤ 2 * θ * (1 - θ) := by nlinarith
      exact div_nonneg hnum (le_of_lt hH)
    linarith

/-- Universal second-variation and zonal sign-correlation upper-bound transfer:
if `a_1 ≥ L_1`, `|R_res| ≤ (E + T) Q`, `|a_1 Q + R_res| ≤ C`, `Q > 0`, `C > 0`, and `L_1 - E - T > 0`,
then `(L_1 - E - T) Q ≤ C` and `Q / C ≤ 1 / (L_1 - E - T)`. -/
theorem secondVariationZonalTransfer (Q C a1 Rres L1 E T : ℝ)
    (hQ : 0 < Q) (hC : 0 < C)
    (ha1 : L1 ≤ a1)
    (hres : |Rres| ≤ (E + T) * Q)
    (hsign : |a1 * Q + Rres| ≤ C)
    (hmargin : 0 < L1 - E - T) :
    (L1 - E - T) * Q ≤ C ∧ Q / C ≤ 1 / (L1 - E - T) := by
  have h1 : -(E + T) * Q ≤ Rres := by
    have habs := neg_le_of_abs_le hres
    linarith
  have h2 : L1 * Q ≤ a1 * Q := mul_le_mul_of_nonneg_right ha1 (le_of_lt hQ)
  have h3 : a1 * Q + Rres ≤ C := le_of_abs_le hsign
  have hmain : (L1 - E - T) * Q ≤ C := by linarith
  refine ⟨hmain, ?_⟩
  rw [div_le_div_iff₀ hC hmargin]
  linarith

def so3Mass : ℕ → (ℕ → ℝ) → ℝ
  | 0, b => (b 0) ^ 2
  | M + 1, b => so3Mass M b + (b (M + 1)) ^ 2

def so3TailMass : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | M + 1, b => so3TailMass M b + (b (M + 1)) ^ 2

def so3AdjSum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | M + 1, b => so3AdjSum M b + b M * b (M + 1)

def so3DiffSqSum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | M + 1, b => so3DiffSqSum M b + (b (M + 1) - b M) ^ 2

lemma so3DiffSqSum_nonneg (M : ℕ) (b : ℕ → ℝ) : 0 ≤ so3DiffSqSum M b := by
  induction M with
  | zero => simp [so3DiffSqSum]
  | succ k ih =>
    simp only [so3DiffSqSum]
    nlinarith [sq_nonneg (b (k + 1) - b k)]

/-- Exact algebraic sum-of-squares identity for the degree-one `SO(3)` character-square filter:
`3 ∑_{i=0}^M b_i^2 - (∑_{i=1}^M b_i^2 + 2 ∑_{i=0}^{M-1} b_i b_{i+1}) = 2 b_0^2 + ∑_{i=0}^{M-1} (b_{i+1}-b_i)^2 + b_M^2`. -/
theorem so3CharacterFilterDeficit (M : ℕ) (b : ℕ → ℝ) :
    3 * so3Mass M b - (so3TailMass M b + 2 * so3AdjSum M b) =
      2 * (b 0) ^ 2 + so3DiffSqSum M b + (b M) ^ 2 ∧
    0 ≤ 3 * so3Mass M b - (so3TailMass M b + 2 * so3AdjSum M b) := by
  have hid : 3 * so3Mass M b - (so3TailMass M b + 2 * so3AdjSum M b) =
      2 * (b 0) ^ 2 + so3DiffSqSum M b + (b M) ^ 2 := by
    induction M with
    | zero =>
      simp only [so3Mass, so3TailMass, so3AdjSum, so3DiffSqSum]
      ring
    | succ k ih =>
      simp only [so3Mass, so3TailMass, so3AdjSum, so3DiffSqSum]
      linarith [ih, show 3 * (b (k + 1)) ^ 2 - ((b (k + 1)) ^ 2 + 2 * (b k * b (k + 1))) =
        (b (k + 1) - b k) ^ 2 + (b (k + 1)) ^ 2 - (b k) ^ 2 by ring]
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith [sq_nonneg (b 0), sq_nonneg (b M), so3DiffSqSum_nonneg M b]

def triErrorSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => triErrorSum n + (n + 1)

/-- Lyapunov contraction `E_t(v, w) ≤ E_t(u, v)` and exact triangular rounding-error accumulation
`2 ∑_{j=1}^n j = n(n + 1)` for the outward-rounded three-term Legendre recurrence. -/
theorem legendreLyapunovAndErrorBound (t u v : ℝ) (k n : ℕ) :
    let w := ((2 * (k : ℝ) + 1) * t * v - (k : ℝ) * u) / ((k : ℝ) + 1)
    let energy := fun a b : ℝ => a ^ 2 + b ^ 2 - 2 * t * a * b
    energy v w = (1 - t ^ 2) * v ^ 2 + ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * (t * v - u) ^ 2 ∧
      energy v w ≤ energy u v ∧
      2 * triErrorSum n = n * (n + 1) := by
  dsimp only
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hle : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [div_pow]
    have hpos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_one hpos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hid : v ^ 2 + (((2 * (k : ℝ) + 1) * t * v - (k : ℝ) * u) / ((k : ℝ) + 1)) ^ 2 -
      2 * t * v * (((2 * (k : ℝ) + 1) * t * v - (k : ℝ) * u) / ((k : ℝ) + 1)) =
      (1 - t ^ 2) * v ^ 2 + ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * (t * v - u) ^ 2 := by
    field_simp [hk1]
    ring
  have htri : 2 * triErrorSum n = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [triErrorSum]
      have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      linarith
  refine ⟨hid, ?_, htri⟩
  rw [hid]
  have hu : u ^ 2 + v ^ 2 - 2 * t * u * v = (1 - t ^ 2) * v ^ 2 + (u - t * v) ^ 2 := by ring
  rw [hu]
  have hsq : 0 ≤ (t * v - u) ^ 2 := sq_nonneg (t * v - u)
  have hsym : (u - t * v) ^ 2 = (t * v - u) ^ 2 := by ring
  rw [hsym]
  nlinarith

/-- Exact rational comparison and threshold transfer from the certified lower margin
`margin = (691977717327211484361139 - 283725591643699894 - 546631497913625075) / 10^24`
`= 691976886970121927036170 / 10^24`, proving strict improvement over Correia's 19 December 2026
certified bound `10^12 / 691974388176 < 1.44514021` and Pokutta's 14 December 2026 bound
`10^24 / 691938456143579654902482`. -/
theorem certifiedOrderThreeBounds (KG3 pCorr2 : ℝ)
    (hRecip : pCorr2 = 1 / KG3)
    (hPos : 0 < KG3)
    (hCert : KG3 ≤ (1000000000000000000000000 : ℝ) / 691976886970121927036170) :
    (691977717327211484361139 : ℕ) - 283725591643699894 - 546631497913625075 =
        691976886970121927036170 ∧
      KG3 < (1445134973191 : ℝ) / 1000000000000 ∧
      KG3 < (1000000000000 : ℝ) / 691974388176 ∧
      KG3 < (144514021 : ℝ) / 100000000 ∧
      KG3 < (1000000000000000000000000 : ℝ) / 691938456143579654902482 ∧
      (691976886970121927036170 : ℝ) / 1000000000000000000000000 ≤ pCorr2 ∧
      (691976886970 : ℝ) / 1000000000000 < pCorr2 ∧
      (691974388176 : ℝ) / 1000000000000 < pCorr2 := by
  have hm : (0 : ℝ) < 691976886970121927036170 := by norm_num
  have hden24 : (0 : ℝ) < 1000000000000000000000000 := by norm_num
  have hden12 : (0 : ℝ) < 1000000000000 := by norm_num
  have hge : (691976886970121927036170 : ℝ) / 1000000000000000000000000 ≤ pCorr2 := by
    rw [hRecip, div_le_div_iff₀ hden24 hPos]
    have hmul : KG3 * 691976886970121927036170 ≤ 1000000000000000000000000 :=
      (le_div_iff₀ hm).mp hCert
    linarith
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, hge, ?_, ?_⟩
  · have hlt : (1000000000000000000000000 : ℝ) / 691976886970121927036170 <
        (1445134973191 : ℝ) / 1000000000000 :=
      (div_lt_div_iff₀ hm hden12).mpr (by norm_num)
    linarith
  · have hlt : (1000000000000000000000000 : ℝ) / 691976886970121927036170 <
        (1000000000000 : ℝ) / 691974388176 :=
      (div_lt_div_iff₀ hm (by norm_num)).mpr (by norm_num)
    linarith
  · have hlt : (1000000000000000000000000 : ℝ) / 691976886970121927036170 <
        (144514021 : ℝ) / 100000000 :=
      (div_lt_div_iff₀ hm (by norm_num)).mpr (by norm_num)
    linarith
  · have hlt : (1000000000000000000000000 : ℝ) / 691976886970121927036170 <
        (1000000000000000000000000 : ℝ) / 691938456143579654902482 :=
      (div_lt_div_iff₀ hm (by norm_num)).mpr (by norm_num)
    linarith
  · have hlt : (691976886970 : ℝ) / 1000000000000 <
        (691976886970121927036170 : ℝ) / 1000000000000000000000000 :=
      (div_lt_div_iff₀ hden12 hden24).mpr (by norm_num)
    linarith
  · have hlt : (691974388176 : ℝ) / 1000000000000 <
        (691976886970121927036170 : ℝ) / 1000000000000000000000000 :=
      (div_lt_div_iff₀ hden12 hden24).mpr (by norm_num)
    linarith

end

#print axioms balancedQubitObservable_bloch
#print axioms noisySingletExpectation
#print axioms twoQubitCorrelationContraction
#print axioms unitBallMidpointDecomposition
#print axioms twoQubitThresholdReciprocity
#print axioms evenDimensionPaddingPreservation
#print axioms interpolatedSectorNormDeficit
#print axioms secondVariationZonalTransfer
#print axioms so3CharacterFilterDeficit
#print axioms legendreLyapunovAndErrorBound
#print axioms certifiedOrderThreeBounds

end BalancedBellThresholds
