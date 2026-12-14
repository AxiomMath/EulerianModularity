/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Lattice.Profile

import Mathlib.Analysis.Calculus.Taylor

/-!
# A Riemann sum with a boundary term

Second-order Euler–Maclaurin summation for the row profile [Lemma 5.1, (5.1)]: uniformly in
`0 ≤ a ≤ 1`, `∑_{j<N} f((j+a)/N) = N I - (2π/N) B₂(a) + O(N^{-2})`.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Set

private def taylorPolynomial (f : ℝ → ℝ) (k : ℕ) (z x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (iteratedDeriv i f z / (i.factorial : ℝ)) * (x - z) ^ i

private theorem abs_sub_taylorPolynomial_le {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ ((k : ℕ∞) + 1) f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) f y| ≤ M)
    {z x h : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hh : |x - z| ≤ h) :
    |f x - taylorPolynomial f k z x| ≤ M * h ^ (k + 1) := by
  by_cases heq : z = x
  · subst x
    have hs : taylorPolynomial f k z z = f z := by
      rw [taylorPolynomial, Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero]
      · intro i _ hi
        simp [zero_pow hi]
      · simp
    rw [hs, sub_self, abs_zero]
    exact mul_nonneg hM (pow_nonneg (le_trans (abs_nonneg _) hh) _)
  · obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv heq hf.contDiffOn
    have hpoly : taylorWithinEval f k (uIcc z x) z x = taylorPolynomial f k z x := by
      rw [taylor_within_apply, taylorPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : (i : ℕ∞) ≤ k := by
        have : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact_mod_cast this
      have hi' : ContDiffAt ℝ (i : ℕ∞) f z :=
        (hf.of_le (le_trans ((WithTop.coe_le_coe).2 hik) le_self_add)).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc heq) hi' left_mem_uIcc]
      rw [smul_eq_mul, div_eq_mul_inv]
      ring
    have hy' : y ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hz hx (Ioo_subset_Icc_self hy)
    rw [← hpoly, hrem, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1).factorial)]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (k + 1))).trans
      (mul_le_mul (hbound y hy') (pow_le_pow_left₀ (abs_nonneg _) hh _) (by positivity) hM)

/-- The integral of a shifted monomial, evaluated at the edges of a cell of width `h`. -/
private theorem integral_cell_power (l h a : ℝ) (i : ℕ) :
    (∫ x in l..(l + h), (x - (l + a * h)) ^ i) =
      (((1 - a) ^ (i + 1) - (-a) ^ (i + 1)) / ((i : ℝ) + 1)) * h ^ (i + 1) := by
  let z := l + a * h
  change (∫ x in l..(l + h), (x - z) ^ i) = _
  have hn : (i : ℝ) + 1 ≠ 0 := by positivity
  have hderiv (x : ℝ) : HasDerivAt (fun x => (x - z) ^ (i + 1) / ((i : ℝ) + 1))
      ((x - z) ^ i) x := by
    have H := ((hasDerivAt_pow (i + 1) (x - z)).comp x
      ((hasDerivAt_id x).sub_const z)).div_const ((i : ℝ) + 1)
    change HasDerivAt (fun x => (x - z) ^ (i + 1) / ((i : ℝ) + 1))
      ((↑(i + 1) : ℝ) * (x - z) ^ i * 1 / ((i : ℝ) + 1)) x at H
    rwa [Nat.cast_succ, mul_one, mul_comm ((i : ℝ) + 1), mul_div_cancel_right₀ _ hn] at H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h₁ : l + h - z = (1 - a) * h := by dsimp [z]; ring
  have h₀ : l - z = -a * h := by dsimp [z]; ring
  rw [h₁, h₀, mul_pow, mul_pow]
  ring

private def cellMoment (a h : ℝ) (i : ℕ) : ℝ :=
  (((1 - a) ^ (i + 1) - (-a) ^ (i + 1)) / ((i : ℝ) + 1)) * h ^ (i + 1) /
    (i.factorial : ℝ)

/-- Integrating the Lagrange remainder multiplies its uniform bound by one cell width. -/
private theorem abs_integral_sub_cell_taylor_le {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ ((k : ℕ∞) + 1) f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) f y| ≤ M)
    {l h a : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ l) (hr : l + h ≤ 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    |(∫ x in l..(l + h), f x) -
        ∑ i ∈ Finset.range (k + 1), cellMoment a h i * iteratedDeriv i f (l + a * h)| ≤
      M * h ^ (k + 2) := by
  let z := l + a * h
  let p := taylorPolynomial f k z
  have hp : Continuous p := continuous_finsetSum _ fun i _ => by fun_prop
  have hint : (∫ x in l..(l + h), p x) =
      ∑ i ∈ Finset.range (k + 1), cellMoment a h i * iteratedDeriv i f z := by
    dsimp only [p, taylorPolynomial]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_cell_power]
    unfold cellMoment
    ring
  rw [← hint, ← intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _)]
  have hwidth : |l + h - l| = h := by rw [add_sub_cancel_left, abs_of_nonneg hh]
  rw [← Real.norm_eq_abs, show k + 2 = k + 1 + 1 by rfl, pow_succ, ← mul_assoc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * h ^ (k + 1)) ?_).trans_eq
    (by rw [hwidth])
  intro x hx
  rw [uIoc_of_le (le_add_of_nonneg_right hh)] at hx
  have haz₀ := mul_nonneg ha.1 hh
  have haz₁ : a * h ≤ h := mul_le_of_le_one_left hh ha.2
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  rw [Real.norm_eq_abs]
  exact abs_sub_taylorPolynomial_le hf hM hbound hz ⟨hl.trans hx.1.le, hx.2.trans hr⟩
    (abs_le.mpr ⟨by dsimp [z]; linarith [hx.1], by dsimp [z]; linarith [hx.2]⟩)

private def shiftedSum (f : ℝ → ℝ) (N : ℕ) (a h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, f ((j : ℝ) * h + a * h)

/-- Sum the cell estimates. The factor `N * h = 1` removes one power of the width. -/
private theorem abs_integral_sub_shiftedSum_le {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ ((k : ℕ∞) + 1) f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) f y| ≤ M)
    {N : ℕ} {h a : ℝ} (hh : 0 ≤ h) (hNh : (N : ℝ) * h = 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    |(∫ x in (0 : ℝ)..1, f x) -
        ∑ i ∈ Finset.range (k + 1), cellMoment a h i * shiftedSum (iteratedDeriv i f) N a h| ≤
      M * h ^ (k + 1) := by
  have hpartition : (∑ j ∈ Finset.range N, ∫ x in (j : ℝ) * h..((j : ℝ) * h + h), f x) =
      ∫ x in (0 : ℝ)..1, f x := by
    simpa only [Nat.cast_succ, add_mul, one_mul, Nat.cast_zero, zero_mul, hNh] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := fun j => (j : ℝ) * h) (n := N)
        fun _ _ => hf.continuous.intervalIntegrable _ _)
  simp only [shiftedSum, Finset.mul_sum]
  rw [← hpartition, Finset.sum_comm (s := Finset.range (k + 1)), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range N, M * h ^ (k + 2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjN : (j : ℝ) + 1 ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hr : (j : ℝ) * h + h ≤ 1 := by
        calc
          (j : ℝ) * h + h = ((j : ℝ) + 1) * h := by ring
          _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hjN hh
          _ = 1 := hNh
      exact abs_integral_sub_cell_taylor_le hf hM hbound hh (by positivity) hr ha
    _ = M * h ^ (k + 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show k + 2 = k + 1 + 1 by rfl,
        pow_succ]
      calc
        (N : ℝ) * (M * (h ^ (k + 1) * h)) = M * h ^ (k + 1) * (N * h) := by ring
        _ = M * h ^ (k + 1) := by rw [hNh, mul_one]

private def firstMoment (a : ℝ) : ℝ := 1 / 2 - a

private def secondMoment (a : ℝ) : ℝ := ((1 - a) ^ 3 + a ^ 3) / 6

private theorem cellMoment_zero (a h : ℝ) : cellMoment a h 0 = h := by
  norm_num [cellMoment]

private theorem cellMoment_one (a h : ℝ) : cellMoment a h 1 = firstMoment a * h ^ 2 := by
  norm_num [cellMoment, firstMoment]
  ring_nf
  simp

private theorem cellMoment_two (a h : ℝ) : cellMoment a h 2 = secondMoment a * h ^ 3 := by
  norm_num [cellMoment, secondMoment, Nat.factorial_succ]
  ring

/-- The three Taylor estimates (5.2)–(5.4), written for the unscaled integrals. -/
private theorem shiftedSum_estimates {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f y| ≤ M)
    {N : ℕ} {h a : ℝ} (hh : 0 ≤ h) (hNh : (N : ℝ) * h = 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    |(∫ x in (0 : ℝ)..1, f x) -
        (h * shiftedSum f N a h + firstMoment a * h ^ 2 * shiftedSum (deriv f) N a h +
          secondMoment a * h ^ 3 * shiftedSum (deriv (deriv f)) N a h)| ≤ M * h ^ 3 ∧
    |f 1 - f 0 -
        (h * shiftedSum (deriv f) N a h +
          firstMoment a * h ^ 2 * shiftedSum (deriv (deriv f)) N a h)| ≤ M * h ^ 2 ∧
    |deriv f 1 - deriv f 0 - h * shiftedSum (deriv (deriv f)) N a h| ≤ M * h := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hdiff := (contDiff_infty_iff_deriv.mp hf).1
  have hdiff₁ := (contDiff_infty_iff_deriv.mp hf₁).1
  have hFTC₁ := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hdiff x) (hf₁.continuous.intervalIntegrable _ _)
  have hFTC₂ := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hdiff₁ x) (hf₂.continuous.intervalIntegrable _ _)
  have hD₂ : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have hD₃ : iteratedDeriv 3 f = iteratedDeriv 2 (deriv f) := iteratedDeriv_succ'
  have horder (k : ℕ) : (↑(k : ℕ∞) : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact le_top
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      cellMoment_zero, cellMoment_one, cellMoment_two, iteratedDeriv_zero, iteratedDeriv_one, hD₂]
      using abs_integral_sub_shiftedSum_le (k := 2) (hf.of_le (horder 2))
        hM hbound hh hNh ha
  · simpa only [show 1 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      cellMoment_zero, cellMoment_one, iteratedDeriv_zero, iteratedDeriv_one, hFTC₁]
      using abs_integral_sub_shiftedSum_le (k := 1) (hf₁.of_le (horder 1))
        hM (by simpa only [hD₃] using hbound) hh hNh ha
  · simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cellMoment_zero,
      iteratedDeriv_zero, hFTC₂, pow_one]
      using abs_integral_sub_shiftedSum_le (k := 0) (hf₂.of_le (horder 0))
        hM (by simpa only [hD₃, show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
          using hbound) hh hNh ha

private theorem moment_sq_sub (a : ℝ) :
    firstMoment a ^ 2 - secondMoment a = bernoulliTwo a / 2 := by
  rw [bernoulliTwo_eq]
  unfold firstMoment secondMoment
  ring

private theorem abs_firstMoment_le_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    |firstMoment a| ≤ 1 := by
  rw [firstMoment, abs_le]
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

private theorem abs_moment_sq_sub_le_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    |firstMoment a ^ 2 - secondMoment a| ≤ 1 := by
  rw [moment_sq_sub, bernoulliTwo_eq, abs_le]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (a - 1 / 2 : ℝ)]
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]

/-- Eliminate the two derivative sums, retaining the uniform error bound. -/
private theorem abs_shiftedSum_sub_boundary_le {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f y| ≤ M)
    {N : ℕ} {h a : ℝ} (hh : 0 < h) (hNh : (N : ℝ) * h = 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    |shiftedSum f N a h - ((∫ x in (0 : ℝ)..1, f x) / h - firstMoment a * (f 1 - f 0) +
        (firstMoment a ^ 2 - secondMoment a) * h * (deriv f 1 - deriv f 0))| ≤
      3 * M * h ^ 2 := by
  let I := ∫ x in (0 : ℝ)..1, f x
  let s := shiftedSum f N a h
  let s₁ := shiftedSum (deriv f) N a h
  let s₂ := shiftedSum (deriv (deriv f)) N a h
  let c := firstMoment a
  let d := secondMoment a
  let Δ := f 1 - f 0
  let Δ₁ := deriv f 1 - deriv f 0
  let e₀ := I - (h * s + c * h ^ 2 * s₁ + d * h ^ 3 * s₂)
  let e₁ := Δ - (h * s₁ + c * h ^ 2 * s₂)
  let e₂ := Δ₁ - h * s₂
  obtain ⟨he₀, he₁, he₂⟩ : |e₀| ≤ M * h ^ 3 ∧ |e₁| ≤ M * h ^ 2 ∧ |e₂| ≤ M * h :=
    shiftedSum_estimates hf hM hbound hh.le hNh ha
  have helim : s - (I / h - c * Δ + (c ^ 2 - d) * h * Δ₁) =
      -e₀ / h + c * e₁ - (c ^ 2 - d) * (h * e₂) := by
    dsimp only [e₀, e₁, e₂]
    field_simp [hh.ne']
    ring
  change |s - (I / h - c * Δ + (c ^ 2 - d) * h * Δ₁)| ≤ _
  rw [helim]
  have h₀ : |-e₀ / h| ≤ M * h ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
    simpa only [mul_assoc, ← pow_succ] using he₀
  have h₁ : |c * e₁| ≤ M * h ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_firstMoment_le_one ha)).trans he₁
  have h₂ : |(c ^ 2 - d) * (h * e₂)| ≤ M * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hh]
    calc
      _ ≤ h * |e₂| := mul_le_of_le_one_left (by positivity) (abs_moment_sq_sub_le_one ha)
      _ ≤ h * (M * h) := mul_le_mul_of_nonneg_left he₂ hh.le
      _ = M * h ^ 2 := by ring
  have htriangle := abs_sub_le (-e₀ / h + c * e₁) 0 ((c ^ 2 - d) * (h * e₂))
  rw [sub_zero, zero_sub, abs_neg] at htriangle
  linarith [abs_add_le (-e₀ / h) (c * e₁)]

/-- **Lemma 5.1.** -/
theorem riemannSum_latticeProfile :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ a ∈ Set.Icc (0 : ℝ) 1,
      |∑ j ∈ Finset.range N, latticeProfile ((j + a) / N) -
          (N * profileIntegral - 2 * Real.pi / N * bernoulliTwo a)| ≤ C / N ^ 2 := by
  have hcont : Continuous (iteratedDeriv 3 latticeProfile) :=
    contDiff_latticeProfile.continuous_iteratedDeriv 3 (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    (s := Icc (0 : ℝ) 1)
  have hbound' : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 latticeProfile y| ≤ M := by
    simpa only [Real.norm_eq_abs] using hbound
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound' 0 (by simp))
  refine ⟨3 * M, ?_⟩
  intro N hN a ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let h : ℝ := 1 / N
  have hh : 0 < h := one_div_pos.mpr hN'
  have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hN'.ne'
  have hs : shiftedSum latticeProfile N a h =
      ∑ j ∈ Finset.range N, latticeProfile ((j + a) / N) := by
    unfold shiftedSum
    exact Finset.sum_congr rfl fun j _ => by rw [add_div]; simp only [h, mul_one_div]
  have hΔ : latticeProfile 1 - latticeProfile 0 = 0 := by simp
  have hΔ₁ : deriv latticeProfile 1 - deriv latticeProfile 0 = -4 * Real.pi := by
    norm_num [deriv_latticeProfile]
    ring
  have hc := abs_shiftedSum_sub_boundary_le contDiff_latticeProfile hM hbound' hh hNh ha
  rw [hs, hΔ, hΔ₁, mul_zero, sub_zero, moment_sq_sub] at hc
  have hmain : profileIntegral / h + bernoulliTwo a / 2 * h * (-4 * Real.pi) =
      N * profileIntegral - 2 * Real.pi / N * bernoulliTwo a := by
    dsimp [h]
    field_simp [hN'.ne']
    ring
  change |(∑ j ∈ Finset.range N, latticeProfile ((j + a) / N)) -
    (profileIntegral / h + bernoulliTwo a / 2 * h * (-4 * Real.pi))| ≤ 3 * M * h ^ 2 at hc
  rw [hmain] at hc
  simpa only [h, div_pow, one_pow, mul_one_div] using hc

end EulerianModularity
