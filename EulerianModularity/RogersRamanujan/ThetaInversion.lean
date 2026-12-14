/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.Bilateral
public import EulerianModularity.Lattice.Limit
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Reciprocity for a shifted Gaussian and the inversion matrix

Dividing `K_x` by `J(x)` cancels the partition factor [(7.1)], and the symmetry of
Proposition 5.2 then gives [(7.2)] the theta inversion formula [Lemma 7.1, (7.3)]
`√x ∑_{j ∈ ℤ} (-1)^j e^{-πx(j+v)²} = ∑_{u odd} e^{-πu²/(4x)} cos(πuv)` for `x > 0`, `|v| < 1/2`,
without Poisson summation. Sorting odd `u` by residues modulo `10` gives the inversion matrix
for `(Θ₁, Θ₃)` [(7.4), (7.5)].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology
open scoped Matrix

private theorem exp_neg_two_pi_lt_one {t : ℝ} (ht : 0 < t) :
    Real.exp (-2 * π * t) < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])

private theorem durfeeE_I_mul_eq_pos {t : ℝ} (ht : 0 < t) :
    ∃ p : ℝ, 0 < p ∧ durfeeE (I * t) = (p : ℂ) := by
  refine ⟨_, mul_pos (Real.exp_pos _) ?_, durfeeE_I_mul t⟩
  exact durfeeSeries_pos (Real.exp_pos _) (exp_neg_two_pi_lt_one ht)

/-- **(7.1).** Dividing the determinant limit by its mean cancels the Durfee factor. -/
theorem kernelK_div_meanSquareJ {x a b : ℝ} (hx : 0 < x)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    kernelK x a b / meanSquareJ x =
      Real.sqrt (2 * x) * ‖shiftedGaussianSum x a (cexp (2 * π * I * b))‖ ^ 2 := by
  obtain ⟨p, hp, hep⟩ := durfeeE_I_mul_eq_pos hx
  have h := kernelK_eq hx ha hb
  have hj := meanSquareJ_eq hx
  rw [hep] at h hj
  have hk : kernelK x a b = p ^ 2 * ‖shiftedGaussianSum x a (cexp (2 * π * I * b))‖ ^ 2 := by
    exact_mod_cast h
  have hj' : meanSquareJ x = p ^ 2 / Real.sqrt (2 * x) := by exact_mod_cast hj
  have hs : Real.sqrt (2 * x) ≠ 0 := by positivity
  rw [hk, hj']
  field_simp [hp.ne', hs]

/-- **(7.2).** The normalized determinant is unchanged on interchanging the two directions. -/
theorem kernelK_div_meanSquareJ_inv {x a b : ℝ} (hx : 0 < x)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    kernelK x a b / meanSquareJ x = kernelK x⁻¹ b a / meanSquareJ x⁻¹ := by
  rw [kernelK_inv hx ha hb, meanSquareJ_inv hx]

private theorem shiftedGaussianSum_one (x v : ℝ) :
    shiftedGaussianSum x (1 / 2 + v) (cexp (2 * π * I * (0 : ℝ))) =
      ((∑' j : ℤ, (-1 : ℝ) ^ j * Real.exp (-π * x * (j + v) ^ 2) : ℝ) : ℂ) := by
  rw [shiftedGaussianSum, Complex.ofReal_tsum]
  congr 1
  funext j
  simp only [ofReal_zero, mul_zero, exp_zero, one_zpow, mul_one]
  rw [show (j : ℝ) + (1 / 2 + v) - 1 / 2 = j + v by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

private theorem summable_affine_gaussian {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) (r : ℝ) :
    Summable (fun j : ℤ => Real.exp (-c * (d * j + r) ^ 2)) := by
  let q := Real.exp (-c)
  have hgeom : Summable (fun j : ℤ => q ^ j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    exact ⟨by simpa [q] using h, by simpa [q] using h⟩
  refine (hgeom.mul_left (Real.exp (c * (1 + |r|)))).of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show q ^ j.natAbs =
    Real.exp ((j.natAbs : ℝ) * -c) from (Real.exp_nat_mul _ _).symm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hj : (j.natAbs : ℝ) = |(j : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs j)
  have h₁ : |(j : ℝ)| ≤ |d * j + r| + |r| := by
    calc
      _ = 1 * |(j : ℝ)| := (one_mul _).symm
      _ ≤ d * |(j : ℝ)| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ = |(d * j + r) - r| := by
        rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (show 0 ≤ d by linarith)]
      _ ≤ _ := abs_sub _ _
  have h₂ : |d * (j : ℝ) + r| ≤ (d * j + r) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|d * (j : ℝ) + r| - 1 / 2), sq_abs (d * (j : ℝ) + r)]
  rw [hj]
  nlinarith [mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ |r|)) hc.le]

private theorem exp_boundary_twist (v : ℝ) :
    cexp (2 * π * I * ((1 / 2 + v : ℝ) : ℂ)) = -cexp (((2 * π * v : ℝ) : ℂ) * I) := by
  rw [show (2 * π * I * ((1 / 2 + v : ℝ) : ℂ)) =
    (π : ℂ) * I + ((2 * π * v : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private theorem shiftedGaussianSum_boundary {x : ℝ} (hx : 0 < x) (v : ℝ) :
    shiftedGaussianSum x⁻¹ 0 (cexp (2 * π * I * ((1 / 2 + v : ℝ) : ℂ))) =
      cexp (((π * v : ℝ) : ℂ) * I) *
        ((∑' m : ℤ, Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x)) *
          Real.cos (π * (2 * m + 1) * v) : ℝ) : ℂ) := by
  let g (m : ℤ) := Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x))
  let u (m : ℤ) := π * (2 * m + 1) * v
  let f (m : ℤ) := (g m : ℂ) * cexp ((u m : ℂ) * I)
  have hg : Summable g := by
    convert summable_affine_gaussian (c := π / (4 * x)) (d := 2) (by positivity) (by norm_num) 1
      using 1
    funext m
    dsimp [g]
    congr 1
    ring
  have hf : Summable f := hg.of_norm_bounded fun m => by
    have hgm : 0 < g m := Real.exp_pos _
    simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hgm, le_refl]
  have hreal : (∑' m, f m) = ((∑' m, g m * Real.cos (u m) : ℝ) : ℂ) := by
    have hconj : (starRingEnd ℂ) (∑' m, f m) = ∑' m, f m := by
      rw [Complex.conj_tsum, ← (Equiv.neg ℤ |>.trans (Equiv.addRight (-1))).tsum_eq f]
      congr 1
      funext m
      have hu : u (-m + -1) = -u m := by push_cast [u]; ring
      have hg' : g (-m + -1) = g m := by
        dsimp [g]
        push_cast
        congr 1
        ring
      change (starRingEnd ℂ) (f m) = f (-m + -1)
      simp [f, hu, hg', ← Complex.exp_conj]
    apply Complex.ext
    · rw [Complex.re_tsum hf, Complex.ofReal_re]
      simp [f, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    · have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      rw [Complex.ofReal_im]
      linarith
  change _ = _ * ((∑' m, g m * Real.cos (u m) : ℝ) : ℂ)
  rw [← hreal, ← tsum_mul_left, shiftedGaussianSum,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => _)]
  congr 1
  funext m
  change (-1 : ℂ) ^ (m + 1) * (Real.exp (-π * x⁻¹ * (((m + 1 : ℤ) : ℝ) + 0 - 1 / 2) ^ 2) : ℂ) *
      cexp (2 * π * I * ((1 / 2 + v : ℝ) : ℂ)) ^ (m + 1) = _
  have hsign : (-1 : ℂ) ^ (m + 1) * cexp (2 * π * I * ((1 / 2 + v : ℝ) : ℂ)) ^ (m + 1) =
      cexp (((2 * π * v : ℝ) : ℂ) * I) ^ (m + 1) := by
    rw [exp_boundary_twist, ← mul_zpow, neg_mul_neg, one_mul]
  have hexp : Real.exp (-π * x⁻¹ * (((m + 1 : ℤ) : ℝ) + 0 - 1 / 2) ^ 2) = g m := by
    dsimp [g]
    congr 1
    push_cast
    ring
  rw [mul_comm ((-1 : ℂ) ^ (m + 1)), mul_assoc, hsign, hexp, ← Complex.exp_int_mul]
  dsimp [f]
  rw [mul_left_comm (cexp _) (g m : ℂ), ← Complex.exp_add]
  congr 2
  push_cast [u]
  ring

private theorem tendsto_geometric_product {R : Type*} [NormedField R] [CompleteSpace R]
    {q : R} (hq : ‖q‖ < 1) (y : R) (hn : ∀ n : ℕ, 1 - y * q ^ n ≠ 0) :
    ∃ P : R, P ≠ 0 ∧ Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m, (1 - y * q ^ j)) atTop (𝓝 P) := by
  have hs : Summable (fun j : ℕ => ‖-(y * q ^ j)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖y‖
  have hp := (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat
  refine ⟨∏' j : ℕ, (1 + -(y * q ^ j)), ?_, by simpa only [← sub_eq_add_neg] using hp⟩
  exact tprod_one_add_ne_zero_of_summable (by simpa only [← sub_eq_add_neg] using hn) hs

private theorem jacobiL_one_eq_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {a : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) :
    ∃ P : ℝ, 0 < P ∧ jacobiL q (↑(q ^ (a - 1 / 2) : ℝ)) = (P : ℂ) := by
  have factors (b : ℝ) (hb : 0 < b) :
      ∃ p : ℝ, 0 < p ∧ Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m, (1 - q ^ ((j : ℝ) + b)))
        atTop (𝓝 p) := by
    have hpow (j : ℕ) : q ^ ((j : ℝ) + b) = q ^ b * q ^ j := by
      rw [Real.rpow_add hq, Real.rpow_natCast, mul_comm]
    have hpos (j : ℕ) : 0 < 1 - q ^ ((j : ℝ) + b) :=
      sub_pos.mpr (Real.rpow_lt_one hq.le hq₁ (by positivity))
    have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq₁
    obtain ⟨p, hp, h⟩ := tendsto_geometric_product hnorm (q ^ b : ℝ)
      (fun j => by rw [← hpow]; exact (hpos j).ne')
    simp only [← hpow] at h
    exact ⟨p, lt_of_le_of_ne (le_of_tendsto_of_tendsto' tendsto_const_nhds h fun m =>
      Finset.prod_nonneg fun j _ => (hpos j).le) hp.symm, h⟩
  obtain ⟨p, hp, h⟩ := factors a ha
  obtain ⟨p', hp', h'⟩ := factors (1 - a) (sub_pos.mpr ha₁)
  refine ⟨p * p', mul_pos hp hp', ?_⟩
  have hL := tendsto_prod_jacobiL hq hq₁ a (Y := 1) one_ne_zero
  simp only [one_mul, inv_one, mul_one] at hL
  refine tendsto_nhds_unique hL (((Complex.continuous_ofReal.tendsto _).comp (h.mul h')).congr ?_)
  intro m
  simp only [Function.comp_apply, ← Finset.prod_mul_distrib, Complex.ofReal_prod,
    ofReal_mul, ofReal_sub, ofReal_one, add_sub_assoc]

/-- At the endpoint `a = 0`, the first factor is `1 - Y`; the remaining factors pair
with their conjugates. -/
private theorem jacobiL_boundary_eq {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {Y : ℂ}
    (hY : ‖Y‖ = 1) : ∃ P : ℝ, 0 < P ∧
      jacobiL q (↑(q ^ ((0 : ℝ) - 1 / 2) : ℝ) * Y) = (1 - Y) * (P : ℂ) := by
  have hnorm : ‖(q : ℂ)‖ = q := by simp [Real.norm_eq_abs, abs_of_pos hq]
  have hne : Y ≠ 0 := by intro h; simp [h] at hY
  have hfactor (n : ℕ) : 1 - (Y * (q : ℂ)) * (q : ℂ) ^ n ≠ 0 := by
    intro h
    have hh := congrArg norm (sub_eq_zero.mp h)
    simp only [norm_one, norm_mul, norm_pow, hY, hnorm, one_mul, ← pow_succ'] at hh
    exact (pow_lt_one₀ hq.le hq₁ (by omega : n + 1 ≠ 0)).ne hh.symm
  have hqnorm : ‖(q : ℂ)‖ < 1 := hnorm.trans_lt hq₁
  obtain ⟨P, hP, h⟩ := tendsto_geometric_product hqnorm _ hfactor
  have htail : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1 - Y * (q : ℂ) ^ (j + 1)))
      atTop (𝓝 P) := by simpa only [pow_succ', mul_assoc] using h
  have h₁ := (tendsto_prod_jacobiL hq hq₁ 0 hne).comp (tendsto_add_atTop_nat 1)
  have h₂ := (htail.mul_const (1 - Y)).mul
    ((Complex.continuous_conj.tendsto _).comp (htail.comp (tendsto_add_atTop_nat 1)))
  refine ⟨normSq P, Complex.normSq_pos.mpr hP, ?_⟩
  rw [← Complex.mul_conj, mul_left_comm (1 - Y) P, ← mul_assoc]
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  simp only [Function.comp_apply, Complex.inv_eq_conj hY, add_zero, sub_zero,
    Real.rpow_natCast, ← Nat.cast_succ, ofReal_pow, map_prod, map_sub, map_one, map_mul, map_pow,
    Complex.conj_ofReal, Finset.prod_mul_distrib]
  rw [Finset.prod_range_succ' (fun j : ℕ => 1 - Y * (q : ℂ) ^ j)]
  simp

private theorem leftGaussian_pos {x v : ℝ} (hx : 0 < x)
    (hv : v ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    0 < ∑' j : ℤ, (-1 : ℝ) ^ j * Real.exp (-π * x * (j + v) ^ 2) := by
  obtain ⟨p, hp, hep⟩ := durfeeE_I_mul_eq_pos hx
  obtain ⟨P, hP, hL⟩ := jacobiL_one_eq_pos (Real.exp_pos (-2 * π * x))
    (exp_neg_two_pi_lt_one hx) (a := 1 / 2 + v) (by linarith [hv.1]) (by linarith [hv.2])
  have h := phase_identity hx (1 / 2 + v) 0
  rw [shiftedGaussianSum_one, hep, ofReal_zero, mul_zero, exp_zero, mul_one] at h
  -- Match the exponential argument in the unsquared formula to (4.1).
  have hpow : Real.exp (-2 * π * x) ^ ((1 / 2 + v) - 1 / 2) =
      Real.exp (-2 * π * x * ((1 / 2 + v) - 1 / 2)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [← hpow, hL] at h
  simp only [← Complex.ofReal_mul] at h
  have hr := Complex.ofReal_inj.mp h
  exact (mul_pos_iff_of_pos_left hp).mp (hr ▸ mul_pos (Real.exp_pos _) hP)

private theorem rightGaussian_pos {x v : ℝ} (hx : 0 < x)
    (hv : v ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    0 < ∑' m : ℤ, Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x)) * Real.cos (π * (2 * m + 1) * v) := by
  let Y := cexp (2 * π * I * ((1 / 2 + v : ℝ) : ℂ))
  let z := cexp (((π * v : ℝ) : ℂ) * I)
  have hY : ‖Y‖ = 1 := by
    dsimp [Y]
    rw [exp_boundary_twist, norm_neg, Complex.norm_exp_ofReal_mul_I]
  have hphase : 1 - Y = z * (↑(2 * Real.cos (π * v)) : ℂ) := by
    dsimp [Y, z]
    rw [exp_boundary_twist, sub_neg_eq_add,
      show (((2 * π * v : ℝ) : ℂ) * I) = (((π * v : ℝ) : ℂ) * I) + (((π * v : ℝ) : ℂ) * I) by
        push_cast; ring, Complex.exp_add, ← Complex.exp_ofReal_mul_I_re, ← Complex.add_conj,
      ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg, mul_add,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), add_comm]
  obtain ⟨p, hp, hep⟩ := durfeeE_I_mul_eq_pos (inv_pos.mpr hx)
  obtain ⟨P, hP, hL⟩ := jacobiL_boundary_eq (Real.exp_pos (-2 * π * x⁻¹))
    (exp_neg_two_pi_lt_one (inv_pos.mpr hx)) hY
  have hpow : Real.exp (-2 * π * x⁻¹) ^ ((0 : ℝ) - 1 / 2) =
      Real.exp (-2 * π * x⁻¹ * (0 - 1 / 2)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have h := phase_identity (inv_pos.mpr hx) 0 (1 / 2 + v)
  rw [← hpow, hL, hphase, hep, shiftedGaussianSum_boundary hx] at h
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  simp only [mul_assoc] at h
  rw [mul_left_comm _ z, mul_left_comm (p : ℂ) z] at h
  have hr := mul_left_cancel₀ hz h
  have hr' : Real.exp (-π * x⁻¹ * bernoulliTwo 0) * (2 * Real.cos (π * v) * P) =
      p * ∑' m : ℤ, Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x)) * Real.cos (π * (2 * m + 1) * v) := by
    simpa only [← Complex.ofReal_mul, Complex.ofReal_inj, mul_assoc] using hr
  have hc : 0 < Real.cos (π * v) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [mul_pos Real.pi_pos (show 0 < v + 1 / 2 by linarith [hv.1])],
     by nlinarith [mul_pos Real.pi_pos (show 0 < 1 / 2 - v by linarith [hv.2])]⟩
  exact (mul_pos_iff_of_pos_left hp).mp
    (hr' ▸ mul_pos (Real.exp_pos _) (mul_pos (by positivity) hP))

/-- **Lemma 7.1.** For `x > 0` and `-1/2 < v < 1/2`,
`√x ∑_{j ∈ ℤ} (-1)^j e^{-πx(j+v)²} = ∑_{u odd} e^{-πu²/(4x)} cos(πuv)`, where the odd integers
are written `u = 2m + 1`, `m ∈ ℤ`. -/
theorem shiftedTheta_inversion {x v : ℝ} (hx : 0 < x) (hv : v ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    Real.sqrt x * ∑' j : ℤ, (-1 : ℝ) ^ j * Real.exp (-π * x * (j + v) ^ 2) =
      ∑' m : ℤ, Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x)) * Real.cos (π * (2 * m + 1) * v) := by
  let A := ∑' j : ℤ, (-1 : ℝ) ^ j * Real.exp (-π * x * (j + v) ^ 2)
  let B := ∑' m : ℤ, Real.exp (-π * (2 * m + 1) ^ 2 / (4 * x)) * Real.cos (π * (2 * m + 1) * v)
  have ha : 1 / 2 + v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hb : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h := kernelK_div_meanSquareJ_inv hx ha hb
  rw [kernelK_div_meanSquareJ hx ha hb, kernelK_div_meanSquareJ (inv_pos.mpr hx) hb ha,
    shiftedGaussianSum_one, shiftedGaussianSum_boundary hx, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h
  change Real.sqrt (2 * x) * A ^ 2 = Real.sqrt (2 * x⁻¹) * B ^ 2 at h
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_inv, mul_assoc, mul_assoc] at h
  have hsq := mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0) h
  have hx' := Real.sqrt_pos.mpr hx
  have hsq' : (Real.sqrt x * A) ^ 2 = B ^ 2 := by
    rw [mul_pow, pow_two (Real.sqrt x), mul_assoc, hsq, ← mul_assoc,
      mul_inv_cancel₀ hx'.ne', one_mul]
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'
  have hA : 0 < A := leftGaussian_pos hx hv
  have hB : 0 < B := rightGaussian_pos hx hv
  simpa only [abs_of_pos (mul_pos hx' hA), abs_of_pos hB] using habs

private def cosineGaussian (t s u : ℝ) : ℝ :=
  Real.exp (-π * t * u ^ 2 / 20) * Real.cos (π * s * u / 10)

/-- **(7.4).** Lemma 7.1 at `x = 5/t` and `v = s/10` for `s = 1, 3`. -/
theorem rrTheta_inv_eq_tsum {t : ℝ} (ht : 0 < t) {s : ℕ} (hs : s = 1 ∨ s = 3) :
    Real.sqrt (5 / t) * rrTheta s t⁻¹ =
      ∑' m : ℤ, Real.exp (-π * t * (2 * m + 1) ^ 2 / 20) * Real.cos (π * s * (2 * m + 1) / 10) := by
  have hv : (s : ℝ) / 10 ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    rcases hs with rfl | rfl <;> norm_num
  have h := shiftedTheta_inversion (x := 5 / t) (by positivity) hv
  have hl (j : ℤ) :
      -π * (5 / t) * ((j : ℝ) + s / 10) ^ 2 = -π * t⁻¹ * (10 * j + s) ^ 2 / 20 := by
    ring
  have hr (m : ℤ) :
      -π * (2 * (m : ℝ) + 1) ^ 2 / (4 * (5 / t)) = -π * t * (2 * m + 1) ^ 2 / 20 := by
    field_simp
    ring
  simpa only [rrTheta, hl, hr,
    show ∀ u : ℝ, π * u * ((s : ℝ) / 10) = π * s * u / 10 by intro u; ring] using h

private def intResidueFive : Fin 5 × ℤ ≃ ℤ where
  toFun p := 5 * p.2 + (p.1.val : ℤ)
  invFun n := (⟨(n % 5).toNat, by omega⟩, n / 5)
  left_inv := by
    rintro ⟨i, j⟩
    have hb : (i.val : ℤ) < 5 := by exact_mod_cast i.isLt
    have h := (Int.ediv_emod_unique (a := 5 * j + i.val) (b := 5)
      (r := (i.val : ℤ)) (q := j) (by norm_num)).2 ⟨by omega, by omega, hb⟩
    apply Prod.ext
    · apply Fin.ext
      change ((5 * j + (i.val : ℤ)) % 5).toNat = i.val
      rw [h.2, Int.toNat_natCast]
    · exact h.1
  right_inv n := by
    change 5 * (n / 5) + ((n % 5).toNat : ℤ) = n
    omega

private theorem tsum_odds_residues (f : ℝ → ℝ)
    (hf : Summable fun m : ℤ => f (2 * m + 1)) :
    (∑' m : ℤ, f (2 * m + 1)) = ∑ i : Fin 5, ∑' j : ℤ, f (10 * j + (2 * i.val + 1 : ℕ)) := by
  let g (p : Fin 5 × ℤ) := f (2 * (intResidueFive p : ℝ) + 1)
  have hg : Summable g := intResidueFive.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℤ, g p := (intResidueFive.tsum_eq (fun m : ℤ => f (2 * m + 1))).symm
    _ = ∑ i : Fin 5, ∑' j : ℤ, g (i, j) := by rw [hg.tsum_prod, tsum_fintype]
    _ = _ := by
      congr 1
      funext i
      congr 1
      funext j
      dsimp [g, intResidueFive]
      push_cast
      ring_nf

private theorem summable_cosineGaussian {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Summable (fun m : ℤ => cosineGaussian t s (2 * m + 1)) := by
  have h : Summable (fun m : ℤ => Real.exp (-π * t * (2 * m + 1) ^ 2 / 20)) := by
    convert summable_affine_gaussian (c := π * t / 20) (d := 2) (by positivity) (by norm_num) 1
      using 1
    funext m
    congr 1
    ring
  refine h.of_norm_bounded fun m => ?_
  rw [cosineGaussian, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private theorem tsum_cosineGaussian_residue_eq (t : ℝ) {s : ℤ} (hs : Odd s) (r : ℕ) :
    (∑' j : ℤ, cosineGaussian t s (10 * j + r)) = Real.cos (π * s * r / 10) * rrTheta r t := by
  have hsign (j : ℤ) : (-1 : ℝ) ^ (s * j) = (-1 : ℝ) ^ j := by
    rw [zpow_mul, hs.neg_one_zpow]
  rw [rrTheta, ← tsum_mul_left]
  congr 1
  funext j
  rw [cosineGaussian, show π * (s : ℝ) * (10 * (j : ℝ) + r) / 10 =
    π * s * r / 10 + ((s * j : ℤ) : ℝ) * π by push_cast; ring,
    Real.cos_add_int_mul_pi, hsign]
  ring

private theorem tsum_cosineGaussian_residue_reflect (t s r : ℝ) :
    (∑' j : ℤ, cosineGaussian t s (10 * j + (10 - r))) =
      ∑' j : ℤ, cosineGaussian t s (10 * j + r) := by
  let e := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  rw [← e.tsum_eq (fun j : ℤ => cosineGaussian t s (10 * j + (10 - r)))]
  congr 1
  funext j
  change cosineGaussian t s (10 * ((-j + -1 : ℤ) : ℝ) + (10 - r)) = _
  rw [show 10 * ((-j + -1 : ℤ) : ℝ) + (10 - r) = -(10 * (j : ℝ) + r) by push_cast; ring,
    cosineGaussian, cosineGaussian, neg_sq,
    show π * s * -(10 * (j : ℝ) + r) / 10 = -(π * s * (10 * j + r) / 10) by ring,
    Real.cos_neg]

private theorem rrTheta_inv_eq_cos_mul {t : ℝ} (ht : 0 < t) {s : ℕ} (hs : s = 1 ∨ s = 3) :
    Real.sqrt (5 / t) * rrTheta s t⁻¹ =
      2 * (Real.cos (π * s / 10) * rrTheta 1 t + Real.cos (π * s * 3 / 10) * rrTheta 3 t) := by
  have hodd : Odd (s : ℤ) := by rcases hs with rfl | rfl <;> decide
  have hz : Real.cos (π * s * 5 / 10) = 0 := by
    rcases hs with rfl | rfl
    · rw [show π * ((1 : ℕ) : ℝ) * 5 / 10 = π / 2 by norm_num; ring, Real.cos_pi_div_two]
    · rw [show π * ((3 : ℕ) : ℝ) * 5 / 10 = π / 2 + ((1 : ℤ) : ℝ) * π by norm_num; ring,
        Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  rw [rrTheta_inv_eq_tsum ht hs]
  change (∑' m : ℤ, cosineGaussian t s (2 * m + 1)) = _
  rw [tsum_odds_residues _ (summable_cosineGaussian ht s), Fin.sum_univ_five]
  norm_num [Fin.val_natCast]
  have h7 := tsum_cosineGaussian_residue_reflect t s 3
  have h9 := tsum_cosineGaussian_residue_reflect t s 1
  have h1 := tsum_cosineGaussian_residue_eq t hodd 1
  have h3 := tsum_cosineGaussian_residue_eq t hodd 3
  have h5 := tsum_cosineGaussian_residue_eq t hodd 5
  norm_num at h1 h3 h5 h7 h9
  rw [h7, h9, h1, h3, h5, hz, zero_mul, add_zero]
  ring

/-- **(7.5).** `√(5/t) (Θ₁(1/t), Θ₃(1/t)) = 2 [cos(πsr/10)]_{s,r ∈ {1,3}} (Θ₁(t), Θ₃(t))`. -/
theorem rrTheta_inversion {t : ℝ} (ht : 0 < t) :
    Real.sqrt (5 / t) • ![rrTheta 1 t⁻¹, rrTheta 3 t⁻¹] =
      (2 : ℝ) • !![Real.cos (π / 10), Real.cos (3 * π / 10);
          Real.cos (3 * π / 10), Real.cos (9 * π / 10)] *ᵥ ![rrTheta 1 t, rrTheta 3 t] := by
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, mul_add, mul_assoc,
      mul_comm, mul_left_comm] using rrTheta_inv_eq_cos_mul ht (s := 1) (Or.inl rfl)
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, mul_add, mul_assoc,
      mul_comm, mul_left_comm, show (3 : ℝ) * 3 = 9 by norm_num] using
      rrTheta_inv_eq_cos_mul ht (s := 3) (Or.inr rfl)

/-- The equivalent sine entries for the matrix in (7.5), used in Theorem 1.2. -/
theorem rrTheta_cosMatrix_eq_sinMatrix :
    !![Real.cos (π / 10), Real.cos (3 * π / 10);
        Real.cos (3 * π / 10), Real.cos (9 * π / 10)] =
      !![Real.sin (2 * π / 5), Real.sin (π / 5);
        Real.sin (π / 5), -Real.sin (2 * π / 5)] := by
  rw [show Real.cos (π / 10) = Real.sin (2 * π / 5) by
    rw [← Real.cos_pi_div_two_sub (2 * π / 5)]
    congr 1
    ring,
    show Real.cos (3 * π / 10) = Real.sin (π / 5) by
      rw [← Real.cos_pi_div_two_sub (π / 5)]
      congr 1
      ring,
    show Real.cos (9 * π / 10) = -Real.sin (2 * π / 5) by
      rw [show 9 * π / 10 = π - π / 10 by ring, Real.cos_pi_sub,
        ← Real.cos_pi_div_two_sub (2 * π / 5)]
      congr 2
      ring]

end EulerianModularity
