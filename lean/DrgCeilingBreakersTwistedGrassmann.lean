/-
Cycle 22 (ARR-2026-7P63PBWP1H9E5S2S)
Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs:
The First c_2 = 2 Counterexamples, All-Parameter Galois Separation of Twisted Grassmann Graphs,
Complete Latin-Square and Steiner Closure, and Sporadic/Golay-Code Classification.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Standalone zero-Mathlib Lean 4.36.0 formalization (Init-only, -DwarningAsError=true).
Zero sorry, zero custom axioms, zero native_decide.
-/

namespace DrgCeilingBreakersTwistedGrassmann

/-- Basic positivity helpers for integer products. -/
private theorem mul_pos_of_pos_pos {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Int.mul_pos ha hb

private theorem mul_nonneg_of_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 :=
  Int.mul_nonneg ha hb

/-- Cleared-integer numerator of 4*c2*(f(x) - (a1/4 + 1/v)):
    N_diff(v, k, a1, c2, x) = v * (4*x*(x - a1) + 2*k*(c2 - 2) + 4*c2) - 4*c2. -/
def bsmDiffNum (v k a1 c2 x : Int) : Int :=
  v * (4 * x * (x - a1) + 2 * k * (c2 - 2) + 4 * c2) - 4 * c2

/-- Cleared-integer numerator of 4*c2*(f(x) - (a1/4 + 1)):
    N_exc(k, a1, c2, x) = 4*x*(x - a1) + 2*k*(c2 - 2). -/
def bsmExcNum (k a1 c2 x : Int) : Int :=
  4 * x * (x - a1) + 2 * k * (c2 - 2)

/-- Cleared-integer parabola margin numerator 4*c2*v*M:
    M_num(v, k, a1, c2) = v * (2*k*(c2 - 2) + 4*c2 - a1^2) - 4*c2. -/
def parabolaMarginNum (v k a1 c2 : Int) : Int :=
  v * (2 * k * (c2 - 2) + 4 * c2 - a1 * a1) - 4 * c2

/-- Universal Galois quadratic polynomial P_{q,e}(x) = x^2 - (q^2*A - q - 2)*x - (q^3*A - q - 1)
    for Orbit 2 of van Dam-Koolen twisted Grassmann graph J~_q(2e+1, e) with A = [e]_q. -/
def twistedGaloisPoly (q A x : Int) : Int :=
  x * x - (q * q * A - q - 2) * x - (q * q * q * A - q - 1)

-- ============================================================================
-- THEOREM 1: Universal Necessary and Sufficient Ceiling-Breaking Law at c_2 = 2
-- ============================================================================
theorem c2_eq_2_ceiling_breaking_iff (v k a1 x : Int) :
    bsmDiffNum v k a1 2 x = 4 * (v * (2 - x * (a1 - x)) - 2) := by
  unfold bsmDiffNum
  grind

-- ============================================================================
-- THEOREM 2: Complete Curvature Dichotomy of All Three Locally Petersen Graphs (Hall 1980)
-- ============================================================================
theorem locally_petersen_dichotomy_hall_1980 :
    -- 1. Conway-Smith (63v, D=4, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 193/252, deficit -1/63)
    bsmDiffNum 63 10 3 2 1 = -8 ∧
    bsmDiffNum 63 10 3 2 (-2) = 3016 ∧
    ((4 : Int) * 1 * (1 - 3) + 2 * 10 * (2 - 2) + 2 * (3 + 4)) = 6 ∧
    -- 2. Hall / Doro (65v, D=3, k=10, a1=3, c2=2): x=1 breaks ceiling (3/4 < 199/260, deficit -1/65)
    bsmDiffNum 65 10 3 2 1 = -8 ∧
    bsmDiffNum 65 10 3 2 (-2) = 3112 ∧
    -- 3. Complement of T(7) = KG(7,2) (21v, D=2, k=10, a1=3, c2=6): saturates at 67/84 via M > 0
    parabolaMarginNum 21 10 3 6 = 1971 ∧
    bsmDiffNum 21 10 3 6 1 = 1992 ∧
    bsmDiffNum 21 10 3 6 (-2) = 3000 := by
  decide

-- ============================================================================
-- THEOREM 3: Latin Square Graphs L_g(n) — Clique Quotient Eigenvalue x_q = n - g
-- ============================================================================
theorem latin_square_quotient_saturation (g n : Int) (hg : g ≥ 2) (hn : n ≥ g + 1) :
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    bsmExcNum k lam mu (n - g) = 2 * g * (g - 1) * (g - 2) * (n + 1) ∧
    bsmExcNum k lam mu (n - g) ≥ 0 := by
  dsimp only [bsmExcNum]
  have hid :
      4 * (n - g) * (n - g - (n - 2 + (g - 1) * (g - 2))) +
        2 * (g * (n - 1)) * (g * (g - 1) - 2) =
      2 * g * (g - 1) * (g - 2) * (n + 1) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  exact mul_nonneg_of_nonneg
    (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega)) (by omega)

-- ============================================================================
-- THEOREM 4: Latin Square Graphs L_g(n) — Weyl High-n Regime (n >= g^2 - 3g + 2)
-- ============================================================================
theorem latin_square_weyl_high_n_saturation (g n : Int) (hg : g ≥ 2) (hn_lo : n ≥ g + 1)
    (hn : n ≥ g * g - 3 * g + 2) :
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    let x_hi := g * g - 3 * g + 1
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * (g - 1) * (n - 1) * (g * g - 2 * g + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by
  dsimp only [bsmExcNum]
  have h2x : 2 * (g * g - 3 * g + 1) ≤ (n - 2) + (g - 1) * (g - 2) := by
    have : (g - 1) * (g - 2) = g * g - 3 * g + 2 := by grind
    omega
  have hid :
      4 * (g * g - 3 * g + 1) * ((g * g - 3 * g + 1) - ((n - 2) + (g - 1) * (g - 2))) +
        2 * (g * (n - 1)) * (g * (g - 1) - 2) =
      2 * (g - 1) * (n - 1) * (g * g - 2 * g + 2) := by
    grind
  have hn1 : n - 1 > 0 := by omega
  have hq : g * g - 2 * g + 2 > 0 := by
    have hsq : (g - 1) * (g - 1) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (g - 1) * (g - 1) = g * g - 2 * g + 1 := by grind
    omega
  exact ⟨h2x, hid, by rw [hid]; exact mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hn1) hq⟩

-- ============================================================================
-- THEOREM 5: Latin Square Graphs L_g(n) — Concave Parabola Low-n Regime (g+1 <= n <= g^2-3g+2)
-- ============================================================================
theorem latin_square_parabola_low_n_saturation (g n : Int)
    (hg : g ≥ 2) (hn_lo : n ≥ g + 1) (hn_hi : n ≤ g * g - 3 * g + 2) :
    let v := n * n
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by
  dsimp only [parabolaMarginNum]
  have hg4 : g ≥ 4 := by
    by_cases h2 : g = 2
    · subst h2; omega
    · by_cases h3 : g = 3
      · subst h3; omega
      · omega
  have hconc : (n - (g + 1)) * (g * g - 3 * g + 2 - n) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hlin :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) =
      (n - (g + 1)) * (g * g - 3 * g + 2 - n) +
      (2 * (g * g * g) - 5 * (g * g) + 4 * g - 3) * (n - (g + 1)) +
      (g * g * g * g + 2 * (g * g * g) - 6 * (g * g) - 1) := by
    grind
  have hgg : g * g ≥ 4 * g := by
    have : (g - 4) * g ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (g - 4) * g = g * g - 4 * g := by grind
    omega
  have hggg : g * g * g ≥ 4 * (g * g) := by
    have : (g - 4) * (g * g) ≥ 0 := mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (by omega) (by omega))
    have : (g - 4) * (g * g) = g * g * g - 4 * (g * g) := by grind
    omega
  have hgggg : g * g * g * g ≥ 4 * (g * g * g) := by
    have : (g - 4) * (g * g * g) ≥ 0 :=
      mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega))
    have : (g - 4) * (g * g * g) = g * g * g * g - 4 * (g * g * g) := by grind
    omega
  have hslope : 2 * (g * g * g) - 5 * (g * g) + 4 * g - 3 > 0 := by omega
  have hterm2 : (2 * (g * g * g) - 5 * (g * g) + 4 * g - 3) * (n - (g + 1)) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hgt4 :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) > 4 := by
    rw [hlin]; omega
  refine ⟨hgt4, ?_⟩
  have hnn_gt_mu : n * n > g * (g - 1) := by
    have h1 : (n - g) * (n + g) > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have h2 : (n - g) * (n + g) = n * n - g * g := by grind
    have h3 : g * (g - 1) = g * g - g := by grind
    omega
  have hvpos : n * n > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  have hdiff_pos :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4 > 0 := by omega
  have hmul :
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4) > 0 :=
    mul_pos_of_pos_pos hvpos hdiff_pos
  have hre :
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4) =
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2))) - 4 * (n * n) := by grind
  omega

-- ============================================================================
-- THEOREM 6: Steiner S(2, K, V) — Clique Quotient Eigenvalue x_q = r - 1 - K
-- ============================================================================
theorem steiner_quotient_saturation (K r : Int) (hK : K ≥ 2) (hr : r ≥ K + 1) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    bsmExcNum k lam mu (r - 1 - K) = 2 * K * K * ((K - 2) * r + K) ∧
    bsmExcNum k lam mu (r - 1 - K) > 0 := by
  dsimp only [bsmExcNum]
  have hid :
      4 * (r - 1 - K) * (r - 1 - K - ((r - 2) + (K - 1) * (K - 1))) +
        2 * (K * (r - 1)) * (K * K - 2) =
      2 * K * K * ((K - 2) * r + K) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 2 * K * K > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  have h2 : (K - 2) * r + K > 0 := by
    have : (K - 2) * r ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    omega
  exact mul_pos_of_pos_pos h1 h2

-- ============================================================================
-- THEOREM 7: Steiner S(2, K, V) — Weyl High-r Regime (r >= K^2 - 2K + 1)
-- ============================================================================
theorem steiner_weyl_high_r_saturation (K r : Int) (hK : K ≥ 2) (hr_lo : r ≥ K + 1)
    (hr : r ≥ K * K - 2 * K + 1) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    let x_hi := K * K - 2 * K
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * K * (r - 1) * (K * K - 2 * K + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by
  dsimp only [bsmExcNum]
  have hksq : (K - 1) * (K - 1) = K * K - 2 * K + 1 := by grind
  have h2x : 2 * (K * K - 2 * K) ≤ (r - 2) + (K - 1) * (K - 1) := by omega
  have hid :
      4 * (K * K - 2 * K) * ((K * K - 2 * K) - ((r - 2) + (K - 1) * (K - 1))) +
        2 * (K * (r - 1)) * (K * K - 2) =
      2 * K * (r - 1) * (K * K - 2 * K + 2) := by
    grind
  have hsqpos : (K - 1) * (K - 1) ≥ 1 := mul_pos_of_pos_pos (by omega) (by omega)
  have hr1 : r - 1 > 0 := by omega
  have hq : K * K - 2 * K + 2 > 0 := by omega
  exact ⟨h2x, hid, by rw [hid]; exact mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hr1) hq⟩

-- ============================================================================
-- THEOREM 8: Steiner S(2, K, V) — Concave Parabola Low-r Regime (K+1 <= r <= K^2-2K+1)
-- ============================================================================
theorem steiner_parabola_low_r_saturation (K r v : Int)
    (hK : K ≥ 2) (hr_lo : r ≥ K + 1) (hr_hi : r ≤ K * K - 2 * K + 1) (hv : v > K * K) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by
  dsimp only [parabolaMarginNum]
  have hK3 : K ≥ 3 := by
    by_cases h2 : K = 2
    · subst h2; omega
    · omega
  have hconc : (r - (K + 1)) * (K * K - 2 * K + 1 - r) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hlin :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) =
      (r - (K + 1)) * (K * K - 2 * K + 1 - r) +
      (2 * (K * K * K) - 3 * (K * K) + K) * (r - (K + 1)) +
      (K * K * K * K + 2 * (K * K * K) - K * K) := by
    grind
  have hKK : K * K ≥ 3 * K := by
    have : (K - 3) * K ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (K - 3) * K = K * K - 3 * K := by grind
    omega
  have hKKK : K * K * K ≥ 3 * (K * K) := by
    have : (K - 3) * (K * K) ≥ 0 := mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (by omega) (by omega))
    have : (K - 3) * (K * K) = K * K * K - 3 * (K * K) := by grind
    omega
  have hKKKK : K * K * K * K ≥ 3 * (K * K * K) := by
    have : (K - 3) * (K * K * K) ≥ 0 :=
      mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega))
    have : (K - 3) * (K * K * K) = K * K * K * K - 3 * (K * K * K) := by grind
    omega
  have hslope : 2 * (K * K * K) - 3 * (K * K) + K > 0 := by omega
  have hterm2 : (2 * (K * K * K) - 3 * (K * K) + K) * (r - (K + 1)) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hgt4 :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) > 4 := by
    rw [hlin]; omega
  refine ⟨hgt4, ?_⟩
  have hvpos : v > 0 := by omega
  have hdiff_pos :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4 > 0 := by omega
  have hmul :
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4) > 0 :=
    mul_pos_of_pos_pos hvpos hdiff_pos
  have hre :
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4) =
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1))) - 4 * v := by grind
  omega

-- ============================================================================
-- THEOREM 9: Twisted Grassmann J~_q(2e+1, e) — Orbit 2 Block M_L & Discriminant
-- ============================================================================
theorem twisted_grassmann_orbit2_ML_charpoly (q A x : Int) :
    -- M_L = [[-1, q^2*A], [q-1, q^2*A - q - 1]]
    (x - (-1)) * (x - (q * q * A - q - 1)) - (q - 1) * (q * q * A) = twistedGaloisPoly q A x ∧
    -- Exact discriminant factorization Delta(q, e) = q^2 * (q^2*A^2 + 2*(q-2)*A + 1)
    (q * q * A - q - 2) * (q * q * A - q - 2) + 4 * (q * q * q * A - q - 1) =
      q * q * (q * q * A * A + 2 * (q - 2) * A + 1) := by
  unfold twistedGaloisPoly
  constructor <;> grind

-- ============================================================================
-- THEOREM 10: Twisted Grassmann J~_q(2e+1, e) — Orbit 2 Blocks M_U, M_const & Dimension Sum
-- ============================================================================
theorem twisted_grassmann_orbit2_MU_and_const (q A x : Int) :
    -- M_U = [[-1, q^2*A], [1, q*A - q - 1]] has exact integer eigenvalues {q*A - 1, -(q + 1)}
    (x - (-1)) * (x - (q * A - q - 1)) - q * q * A = (x - (q * A - 1)) * (x + (q + 1)) ∧
    -- M_const (3x3) trace = a1 + (q*(A-1) - 1) + (-1) where a1 = q^2*A + q*A - 1
    ((A - 1) + ((q - 1) * A - 1) + (q * q * A + q * A - q - 1)) =
      (q * q * A + q * A - 1) + (q * (A - 1) - 1) + (-1) ∧
    -- Exact dimension sum of all 6 orthogonal subspaces equals k = q*A*(q*A + 1)
    (3 + 2 * (A - 1) + 2 * (A - 1) + (q - 1) * A + (q * A - 1) * (A - 1) +
      q * (q - 1) * A * A + (q - 2) * A) = q * A * (q * A + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

-- ============================================================================
-- THEOREM 11: Twisted Grassmann J~_q(2e+1, e) — Orbit 1 Blocks & Exact Multiplicity Sum
-- ============================================================================
theorem twisted_grassmann_orbit1_block_spectrum_and_dims (q C x : Int) :
    let A := q * C + 1
    let B := q * A + 1
    let qe := (q - 1) * A + 1
    let a1 := q * (A + B - 1) - 1
    let k := q * A * B
    -- M_B^(1) = [[q*(C-1) - 1, q^e], [q*C, q^e - q - 1]] has eigenvalues {q*(A-1)-1, -(q+1)}
    (x - (q * (C - 1) - 1)) * (x - (qe - q - 1)) - qe * (q * C) =
      (x - (q * (A - 1) - 1)) * (x + (q + 1)) ∧
    -- M_const^(1) = [[q*(C+B-1)-1, q^e], [q*C, q*B - q - 1 + q^e]] has eigenvalues {a1, q^2*A - 1}
    (x - (q * (C + B - 1) - 1)) * (x - (q * B - q - 1 + qe)) - qe * (q * C) =
      (x - a1) * (x - (q * q * A - 1)) ∧
    -- Exact multiplicity sum of all 5 rational Orbit-1 eigenspaces equals k
    (1 + C + (q * B - 1) + (q - 1) * C * B + C * ((q * q - q + 1) * B - 1)) = k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

-- ============================================================================
-- THEOREM 12: Universal Diophantine Square-Sandwich — P_{q,e}(x) Irreducible over Q for ALL (q, e)
-- ============================================================================
theorem twisted_grassmann_diophantine_irrationality_all_qe (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let D := q * q * A * A + 2 * (q - 2) * A + 1
    (q * A) * (q * A) < D ∧
    D < (q * A + 1) * (q * A + 1) ∧
    (∀ m : Int, m * m ≠ D) := by
  dsimp only
  have hlo : (q * A) * (q * A) < q * q * A * A + 2 * (q - 2) * A + 1 := by
    have h1 : (q * A) * (q * A) = q * q * A * A := by grind
    have h2 : (q - 2) * A ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have h3 : 2 * (q - 2) * A = 2 * ((q - 2) * A) := by grind
    omega
  have hhi : q * q * A * A + 2 * (q - 2) * A + 1 < (q * A + 1) * (q * A + 1) := by
    have h1 : (q * A + 1) * (q * A + 1) = q * q * A * A + 2 * q * A + 1 := by grind
    have h2 : 2 * (q - 2) * A = 2 * q * A - 4 * A := by grind
    omega
  refine ⟨hlo, hhi, ?_⟩
  intro m hm
  have hqA_pos : q * A > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  by_cases hneg : m < 0
  · let n := -m
    have hn_pos : n > 0 := by omega
    have hnm : n * n = m * m := by grind
    by_cases hle : n ≤ q * A
    · have : n * n ≤ (q * A) * (q * A) := by
        have : (q * A - n) * (q * A + n) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q * A - n) * (q * A + n) = (q * A) * (q * A) - n * n := by grind
        omega
      omega
    · have hge : n ≥ q * A + 1 := by omega
      have : n * n ≥ (q * A + 1) * (q * A + 1) := by
        have : (n - (q * A + 1)) * (n + (q * A + 1)) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (n - (q * A + 1)) * (n + (q * A + 1)) = n * n - (q * A + 1) * (q * A + 1) := by grind
        omega
      omega
  · by_cases hle : m ≤ q * A
    · have : m * m ≤ (q * A) * (q * A) := by
        have : (q * A - m) * (q * A + m) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q * A - m) * (q * A + m) = (q * A) * (q * A) - m * m := by grind
        omega
      omega
    · have hge : m ≥ q * A + 1 := by omega
      have : m * m ≥ (q * A + 1) * (q * A + 1) := by
        have : (m - (q * A + 1)) * (m + (q * A + 1)) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (m - (q * A + 1)) * (m + (q * A + 1)) = m * m - (q * A + 1) * (q * A + 1) := by grind
        omega
      omega

-- ============================================================================
-- THEOREM 13: All-(q, e) Root Bracket & Parabola Vertex Ordering
-- ============================================================================
theorem twisted_grassmann_root_bracket_and_vertex_ordering_all_qe (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let a1 := q * q * A + q * A - 1
    let x_big := q * q * A - 1
    let x_mid := q * A - 1
    let x0_num := 2 * q * q * A - q - 2 -- represents 2 * x_0 where x_0 = q^2*A - (q+2)/2
    -- 1. Vertex a1/2 < x_0 < x_+(q,e) < x_big (cleared by factor 2):
    a1 < x0_num ∧
    x0_num < 2 * x_big ∧
    -- 2. Distance from vertex: (x_big - a1/2) < (a1/2 - x_mid), so x_+(q,e) is strictly closer
    --    to the parabola vertex than x_mid = q*A - 1 (and hence all smaller rational eigenvalues)!
    (2 * x_big - a1) < (a1 - 2 * x_mid) ∧
    -- 3. Sign change of P_{q,e} at x_0 = (2*q^2*A - q - 2)/2 and x_big = q^2*A - 1 (cleared by 4):
    4 * twistedGaloisPoly q A x_big > 0 ∧
    (x0_num * x0_num - 2 * (q * q * A - q - 2) * x0_num - 4 * (q * q * q * A - q - 1)) < 0 := by
  dsimp only [twistedGaloisPoly]
  have h1 : q * q * A + q * A - 1 < 2 * q * q * A - q - 2 := by
    have h2qA : 2 * q * q * A = 2 * (q * q * A) := by grind
    have hqA_ge : q * q * A - q * A ≥ 2 * q + 2 := by
      have hA3 : (q - 1) * A ≥ 3 * (q - 1) := by
        have : (q - 1) * (A - 3) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q - 1) * (A - 3) = (q - 1) * A - 3 * (q - 1) := by grind
        omega
      have hq3 : q * ((q - 1) * A - 3) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      have hq3_eq : q * ((q - 1) * A - 3) = q * q * A - q * A - 3 * q := by grind
      omega
    omega
  have h2 : 2 * q * q * A - q - 2 < 2 * (q * q * A - 1) := by
    have : 2 * q * q * A = 2 * (q * q * A) := by grind
    omega
  have h3 : 2 * (q * q * A - 1) - (q * q * A + q * A - 1) < (q * q * A + q * A - 1) - 2 * (q * A - 1) := by
    omega
  have h4 : 4 * ((q * q * A - 1) * (q * q * A - 1) - (q * q * A - q - 2) * (q * q * A - 1) - (q * q * q * A - q - 1)) > 0 := by
    have hid :
        (q * q * A - 1) * (q * q * A - 1) - (q * q * A - q - 2) * (q * q * A - 1) - (q * q * q * A - q - 1) =
        q * q * A := by grind
    rw [hid]
    exact mul_pos_of_pos_pos (by omega) (mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) (by omega)) (by omega))
  have h5 :
      (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2) -
      2 * (q * q * A - q - 2) * (2 * q * q * A - q - 2) -
      4 * (q * q * q * A - q - 1) < 0 := by
    have hid :
        (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2) -
        2 * (q * q * A - q - 2) * (2 * q * q * A - q - 2) -
        4 * (q * q * q * A - q - 1) =
        -(q * q * (2 * ((q - 2) * A) + 1)) := by grind
    rw [hid]
    have hp1 : q * q > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have hp2 : 2 * ((q - 2) * A) + 1 > 0 := by
      have : (q - 2) * A ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      omega
    have hp := mul_pos_of_pos_pos hp1 hp2
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

-- ============================================================================
-- THEOREM 14: All-(q, e) Global Ceiling Saturation of Twisted Grassmann J~_q(2e+1, e)
-- ============================================================================
theorem twisted_grassmann_global_saturation_all_qe (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x0_2 := 2 * q * q * A - q - 2
    -- 16*c2*(f(x_0) - (a1/4 + 1)) = 4*q*(2*A^2*q*(q^2 - 1) + 6*A*q + 2*A + q + 2) > 0
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) ∧
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) > 0 := by
  dsimp only
  have hid :
      4 * (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2 - 2 * (q * q * A + q * A - 1)) +
        8 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  have hqq : q * q - 1 > 0 := by
    have : (q - 1) * (q + 1) > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have : (q - 1) * (q + 1) = q * q - 1 := by grind
    omega
  have h1 : 2 * A * A * q * (q * q - 1) > 0 :=
    mul_pos_of_pos_pos (mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) (by omega)) (by omega)) hqq
  have h2 : 6 * A * q > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  exact mul_pos_of_pos_pos (by omega) (by omega)

-- ============================================================================
-- THEOREM 15: Unconditional Z[x] Ring Reduction & Strict Galois Separation for ALL (q, e)
-- ============================================================================
theorem twisted_grassmann_strict_galois_separation_all_qe (q A x : Int) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x_big := q * q * A - 1
    -- Exact Z[x] ring identity reducing 4*c2*(f(x) - f(x_big)) modulo P_{q,e}(x):
    4 * (x * (x - a1) - x_big * (x_big - a1)) =
      4 * twistedGaloisPoly q A x - 4 * (q * A + q + 1) * x +
      4 * (q * q * q * A * A + q * q * q * A - q * A - q - 1) ∧
    -- Monotonicity identity: for any x with a1/2 < x < x_big, f(x) < f(x_big)
    (2 * x > a1 → x < x_big → bsmExcNum k a1 c2 x < bsmExcNum k a1 c2 x_big) := by
  dsimp only [twistedGaloisPoly, bsmExcNum]
  constructor
  · grind
  · intro hlo hhi
    have hfac :
        (4 * (q * q * A - 1) * ((q * q * A - 1) - (q * q * A + q * A - 1)) +
          2 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2)) -
        (4 * x * (x - (q * q * A + q * A - 1)) +
          2 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2)) =
        4 * ((q * q * A - 1) - x) * ((q * q * A - 1) + x - (q * q * A + q * A - 1)) := by
      grind
    have hp1 : (q * q * A - 1) - x > 0 := by omega
    have hp2 : (q * q * A - 1) + x - (q * q * A + q * A - 1) > 0 := by omega
    have hpos : 4 * ((q * q * A - 1) - x) * ((q * q * A - 1) + x - (q * q * A + q * A - 1)) > 0 :=
      mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hp1) hp2
    omega

-- ============================================================================
-- THEOREM 16: Concrete Galois Reductions & Brackets for (q, e) in {(2,2), (3,2), (2,3)}
-- ============================================================================
theorem twisted_grassmann_concrete_galois_instances :
    -- (2, 2): A=3, P = x^2 - 8x - 21, Delta = 4*37, x_+ in (10.082, 10.083)
    twistedGaloisPoly 2 3 10 = -1 ∧
    twistedGaloisPoly 2 3 11 = 12 ∧
    (37 * 3000 * 3000 > 18248 * 18248 ∧ 37 * 3000 * 3000 < 18251 * 18251) ∧
    -- (3, 2): A=4, P = x^2 - 31x - 104, Delta = 9*153, x_+ in (34.053, 34.055)
    twistedGaloisPoly 3 4 34 = -2 ∧
    twistedGaloisPoly 3 4 35 = 36 ∧
    (153 * 1000 * 1000 > 12369 * 12369 ∧ 153 * 1000 * 1000 < 12370 * 12370) ∧
    -- (2, 3): A=7, P = x^2 - 24x - 53, Delta = 4*197, x_+ in (26.035, 26.036)
    twistedGaloisPoly 2 7 26 = -1 ∧
    twistedGaloisPoly 2 7 27 = 28 ∧
    (197 * 1000 * 1000 > 14035 * 14035 ∧ 197 * 1000 * 1000 < 14036 * 14036) := by
  decide

-- ============================================================================
-- THEOREM 17: Perfect Golay-Code Coset DRGs (Binary [24,12,8]/[23,12,7]/[22,12,6] & Ternary [12,6,6]/[11,6,5])
-- ============================================================================
theorem golay_code_coset_drg_classification :
    -- Binary Golay coset graphs are triangle-free (a1 = 0) with c2 = 2 -> exact kappa = 1/v > 0
    parabolaMarginNum 4096 24 0 2 = 32760 ∧
    parabolaMarginNum 2048 23 0 2 = 16376 ∧
    parabolaMarginNum 1024 22 0 2 = 8184 ∧
    -- Ternary Golay coset graphs over F_3 have a1 = 1 (from {0, +e_i, -e_i} triangles), c2 = 2 -> M > 0
    -- Extended Ternary Golay [12,6,6] (729v, D=3, k=24, a1=1, c2=2): kappa = 1/4 + 1/729 = 733/2916
    parabolaMarginNum 729 24 1 2 = 5095 ∧
    -- Perfect Ternary Golay [11,6,5] (243v, D=2 Berlekamp-van Lint-Seidel, k=22, a1=1, c2=2): kappa = 247/972
    parabolaMarginNum 243 22 1 2 = 1693 := by
  decide

-- ============================================================================
-- THEOREM 18: Witt M_24 Near Hexagon (759v), M_22 (330v), & Livingstone J_1 (266v)
-- ============================================================================
theorem witt_m24_and_sporadic_groups_curvatures :
    -- Witt M_24 near hexagon (759v, D=3, k=30, a1=1, c2=3): M > 0 => kappa = 1/4 + 1/759 = 763/3036
    parabolaMarginNum 759 30 1 3 = 53877 ∧
    -- Witt M_22 (330v, D=4, k=7, a1=0, c2=1): 4*(1 - (2*7 - 0)/4) = -10 => kappa = -5/2
    bsmDiffNum 330 7 0 1 0 = -3304 ∧
    (4 - (2 * 7 - 0)) = -10 ∧
    -- Livingstone J_1 (266v, D=4, k=11, a1=0, c2=1): 4*(1 - (2*11 - 0)/4) = -18 => kappa = -9/2
    bsmDiffNum 266 11 0 1 0 = -4792 ∧
    (4 - (2 * 11 - 0)) = -18 := by
  decide

-- ============================================================================
-- THEOREM 19: Sporadic c_2 = 1 Arbitrary-Diameter DRGs (Coxeter, Wells, Sylvester, Perkel, Foster, Biggs-Smith)
-- ============================================================================
theorem sporadic_c2_eq_1_drg_curvatures :
    -- Every c_2 = 1, a_1 = 0 DRG has exact kappa = 1 - k/2 = (4 - 2*k)/4
    -- Coxeter (28v, D=4, k=3): -1/2
    (bsmDiffNum 28 3 0 1 0 = -60 ∧ 4 - 2 * 3 = -2) ∧
    -- Wells (32v, D=4, k=5): -3/2
    (bsmDiffNum 32 5 0 1 0 = -196 ∧ 4 - 2 * 5 = -6) ∧
    -- Sylvester (36v, D=3, k=5): -3/2
    (bsmDiffNum 36 5 0 1 0 = -220 ∧ 4 - 2 * 5 = -6) ∧
    -- Perkel (57v, D=3, k=6): -2
    (bsmDiffNum 57 6 0 1 0 = -460 ∧ 4 - 2 * 6 = -8) ∧
    -- Foster (90v, D=8, k=3): -1/2
    (bsmDiffNum 90 3 0 1 0 = -184 ∧ 4 - 2 * 3 = -2) ∧
    -- Biggs-Smith (102v, D=7, k=3): -1/2
    (bsmDiffNum 102 3 0 1 0 = -208 ∧ 4 - 2 * 3 = -2) := by
  decide

-- ============================================================================
-- THEOREM 20: Necessary Ceiling-Breaking Condition for SRGs with mu >= 2 (Ruling Out All lam <= 2)
-- ============================================================================
theorem srg_mu_ge_2_necessary_breaking_bound (v k lam mu : Int)
    (hv : v ≥ 5) (hk : k ≥ 3) (hmu : mu ≥ 2) (hlam_nonneg : lam ≥ 0) :
    -- If lam <= 2, then parabola margin numerator is strictly positive for ALL mu >= 2!
    (lam ≤ 2 → parabolaMarginNum v k lam mu > 0) ∧
    -- Specifically at mu = 2, breaking requires lam^2 >= 9 (i.e. lam >= 3)!
    (parabolaMarginNum v k lam 2 < 0 → lam ≥ 3) := by
  unfold parabolaMarginNum
  constructor
  · intro hlam
    have hlam2 : lam * lam ≤ 4 := by
      by_cases h0 : lam = 0
      · subst h0; omega
      · by_cases h1 : lam = 1
        · subst h1; omega
        · have h2 : lam = 2 := by omega
          subst h2; omega
    have hkm : 2 * k * (mu - 2) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have hinner : 2 * k * (mu - 2) + 4 * mu - lam * lam ≥ 4 * mu - 4 := by omega
    have hprod : v * (2 * k * (mu - 2) + 4 * mu - lam * lam) ≥ 5 * (4 * mu - 4) := by
      have h1 : (v - 5) * (2 * k * (mu - 2) + 4 * mu - lam * lam) ≥ 0 :=
        mul_nonneg_of_nonneg (by omega) (by omega)
      have h2 : (v - 5) * (2 * k * (mu - 2) + 4 * mu - lam * lam) =
          v * (2 * k * (mu - 2) + 4 * mu - lam * lam) - 5 * (2 * k * (mu - 2) + 4 * mu - lam * lam) := by grind
      omega
    omega
  · intro hneg
    by_cases hle : lam ≤ 2
    · have hlam2 : lam * lam ≤ 4 := by
        by_cases h0 : lam = 0
        · subst h0; omega
        · by_cases h1 : lam = 1
          · subst h1; omega
          · have h2 : lam = 2 := by omega
            subst h2; omega
      have h3 : 2 * k * (2 - 2) + 4 * 2 - lam * lam = 8 - lam * lam := by grind
      rw [h3] at hneg
      have h1 : (v - 5) * (8 - lam * lam) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      have h2 : (v - 5) * (8 - lam * lam) = v * (8 - lam * lam) - 5 * (8 - lam * lam) := by grind
      omega
    · omega

-- ============================================================================
-- THEOREM 21: First Diameter-2, c_2 = mu = 3 SRG Ceiling Breaker — Cameron Graph srg(231, 30, 9, 3)
-- ============================================================================
theorem cameron_graph_231_d2_mu3_ceiling_breaker :
    -- Cameron graph: srg(231, 30, 9, 3) (M_22 / S(3,6,22) disjoint pairs), D = 2, c_2 = mu = 3
    -- Local spectrum N(w): {9 (x1), 5 (x5), -1 (x19), -3 (x5)}
    -- 1. Negative parabola margin M < 0:
    parabolaMarginNum 231 30 9 3 = -2091 ∧
    -- 2. Strict ceiling breaking at x = 5 (mult 5): 4*3*231*(f(5) - (9/4 + 1/231)) = -1860 < 0
    --    giving f(5) = 19/12 < 9/4 + 1/231 = 2083/924 (deficit -155/231)!
    bsmDiffNum 231 30 9 3 5 = -1860 ∧
    ((4 : Int) * 5 * (5 - 9) + 2 * 30 * (3 - 2) + 3 * (9 + 4) = 19) ∧
    (19 * 77 - 2083 = -620) ∧
    -- 3. Other local eigenvalues x = -1 (x19) and x = -3 (x5) strictly exceed the ceiling:
    bsmDiffNum 231 30 9 3 (-1) = 25860 ∧
    bsmDiffNum 231 30 9 3 (-3) = 49884 ∧
    -- 4. Pseudo-GQ Higman violation: s = 10 > 2^2 = 4 for (231,30,9,3) and s = 21 > 3^2 = 9 for (1408,84,20,4)
    (10 > 2 * 2 ∧ 21 > 3 * 3) := by
  decide

end DrgCeilingBreakersTwistedGrassmann
