/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Lattice.Limit
public import EulerianModularity.QSeries.Holomorphic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modularity of the Durfee square series

**Theorem 1.1.** With `E(τ) = q^{-1/24} P(q)`, for every `τ` in the upper half-plane,
`E(τ + 1) = e^{-πi/12} E(τ)` and `E(-1/τ) = E(τ) / √(-iτ)`, where the square root is the
principal branch, positive for `τ = it` with `t > 0`. The inversion law is derived from
`J(t) = J(1/t)` [Proposition 5.2] and `J(t) = E(it)² / √(2t)` [Lemma 3.3] on the imaginary
axis [(5.10)], and extended to the upper half-plane by the identity theorem [Section 5.3].
No transformation law of the Dedekind eta function is used.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

private theorem durfeeE_imaginary_real_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (π * t / 12) * durfeeSeries (Real.exp (-2 * π * t)) := by
  refine mul_pos (Real.exp_pos _) (durfeeSeries_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr ?_))
  have h := mul_pos Real.pi_pos ht
  linarith

/-- The inversion law on the imaginary axis, `E(i/t) = t^{-1/2} E(it)` [(5.10)]. -/
theorem durfeeE_I_div {t : ℝ} (ht : 0 < t) :
    durfeeE (I / t) = ((Real.sqrt t)⁻¹ : ℂ) * durfeeE (I * t) := by
  let e (u : ℝ) := Real.exp (π * u / 12) * durfeeSeries (Real.exp (-2 * π * u))
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h : e t ^ 2 / Real.sqrt (2 * t) = e t⁻¹ ^ 2 / Real.sqrt (2 * t⁻¹) := by
    have hc := (meanSquareJ_eq ht).symm.trans
      ((congrArg ofReal (meanSquareJ_inv ht)).trans (meanSquareJ_eq (inv_pos.2 ht)))
    rw [durfeeE_I_mul, durfeeE_I_mul] at hc
    exact ofReal_injective (by push_cast; exact hc)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_inv] at h
  have hcross := (div_eq_div_iff (mul_ne_zero h₂.ne' hs.ne')
    (mul_ne_zero h₂.ne' (inv_ne_zero hs.ne'))).mp h
  have he : e t⁻¹ = (Real.sqrt t)⁻¹ * e t := by
    refine (sq_eq_sq₀ (durfeeE_imaginary_real_pos (inv_pos.2 ht)).le
      (mul_pos (inv_pos.2 hs) (durfeeE_imaginary_real_pos ht)).le).mp ?_
    apply (mul_right_injective₀ (mul_ne_zero h₂.ne' hs.ne'))
    calc
      Real.sqrt 2 * Real.sqrt t * e t⁻¹ ^ 2 = e t ^ 2 * (Real.sqrt 2 * (Real.sqrt t)⁻¹) := by
        rw [mul_comm, ← hcross]
      _ = Real.sqrt 2 * Real.sqrt t * ((Real.sqrt t)⁻¹ * e t) ^ 2 := by
        field_simp
  rw [div_eq_mul_inv, ← ofReal_inv, durfeeE_I_mul, durfeeE_I_mul]
  simpa only [e, ofReal_mul, ofReal_inv] using congrArg ofReal he

/-- The translation law `E(τ + 1) = e^{-πi/12} E(τ)`. -/
theorem durfeeE_add_one (τ : ℂ) : durfeeE (τ + 1) = cexp (-(π * I) / 12) * durfeeE τ := by
  unfold durfeeE
  rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring]
  rw [show -(2 * π * I * τ + 2 * π * I) / 24 = -(π * I) / 12 + -(2 * π * I * τ) / 24 by ring,
    exp_add, exp_add, exp_two_pi_mul_I, mul_one, mul_assoc]

private theorem neg_one_div_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa only [neg_div, one_div, inv_neg] using
    UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩

private theorem durfeeE_neg_inv_on_axis {t : ℝ} (ht : 0 < t) :
    durfeeE (-1 / (I * (t : ℂ))) = durfeeE (I * t) / (-I * (I * t)) ^ (1 / 2 : ℂ) := by
  have hI : -I * (I * (t : ℂ)) = t := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hpre : -1 / (I * (t : ℂ)) = I / t := by
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    apply (div_eq_iff (mul_ne_zero I_ne_zero ht₀)).2
    calc
      (-1 : ℂ) = I * I := I_mul_I.symm
      _ = (I / (t : ℂ)) * (I * t) := by field_simp
  have hs : (t : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]
    push_cast
    rfl
  rw [hpre, hI, hs, durfeeE_I_div ht, div_eq_mul_inv, mul_comm]

/-- The inversion law `E(-1/τ) = E(τ) / √(-iτ)` on the upper half-plane. -/
theorem durfeeE_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    durfeeE (-1 / τ) = durfeeE τ / (-I * τ) ^ (1 / 2 : ℂ) := by
  let U := {z : ℂ | 0 < z.im}
  let f (z : ℂ) := durfeeE (-1 / z)
  let g (z : ℂ) := durfeeE z / (-I * z) ^ (1 / 2 : ℂ)
  have hU : IsOpen U := isOpen_im_gt 0
  have h₁ : DifferentiableOn ℂ f U := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      intro hz₀
      simp [hz₀, U] at hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => -1 / w) z :=
      (differentiableAt_const _).div differentiableAt_id hz₀
    exact ((differentiableOn_durfeeE.differentiableAt
      (hU.mem_nhds (neg_one_div_im_pos hz))).comp z hd).differentiableWithinAt
  have h₂ : DifferentiableOn ℂ g U := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hre : 0 < (-I * z).re := by simpa only [neg_mul, neg_re, I_mul_re, neg_neg] using hz'
    have hbase : DifferentiableAt ℂ (fun w : ℂ => -I * w) z :=
      (differentiableAt_const _).mul differentiableAt_id
    have hs := hbase.cpow (differentiableAt_const (1 / 2 : ℂ))
      (mem_slitPlane_iff.mpr (Or.inl hre))
    have hne : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (by
      intro h
      simp [h] at hre))
    exact DifferentiableAt.differentiableWithinAt <|
      (differentiableOn_durfeeE.differentiableAt (hU.mem_nhds hz)).div hs hne
  -- Approach `I` along the imaginary axis from heights greater than one.
  have hright : (𝓝[Set.Ioi (1 : ℝ)] 1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioi]; exact le_rfl)
  have hevent : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (1 : ℝ)] 1, 1 < t := self_mem_nhdsWithin
  have htend : Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[≠] I) := by
    change Tendsto _ _ (𝓝 I ⊓ 𝓟 ({I}ᶜ : Set ℂ))
    rw [tendsto_inf, tendsto_principal]
    refine ⟨?_, hevent.mono fun t ht => ?_⟩
    · have hc : Continuous (fun t : ℝ => I * (t : ℂ)) := by fun_prop
      simpa only [ofReal_one, mul_one] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      exact ht.ne' (by simpa [mul_im] using congrArg Complex.im h)
  have heq : ∃ᶠ z in 𝓝[≠] I, f z = g z :=
    htend.frequently ((hevent.mono fun t ht => durfeeE_neg_inv_on_axis
        (zero_lt_one.trans ht)).frequently)
  exact (h₁.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (h₂.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected (by simp [U]) heq hτ

/-- **Theorem 1.1.** -/
theorem durfeeE_modular {τ : ℂ} (hτ : 0 < τ.im) :
    durfeeE (τ + 1) = cexp (-(π * I) / 12) * durfeeE τ ∧
      durfeeE (-1 / τ) = durfeeE τ / (-I * τ) ^ (1 / 2 : ℂ) :=
  ⟨durfeeE_add_one τ, durfeeE_neg_inv hτ⟩

/-- The inversion formula for `P` itself [(1.7)]:
`P(e^{2πiτ}) = √(-iτ) exp(πi/12 (τ + 1/τ)) P(e^{-2πi/τ})`. -/
theorem durfeeSeries_inversion {τ : ℂ} (hτ : 0 < τ.im) :
    durfeeSeries (cexp (2 * π * I * τ)) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I / 12 * (τ + 1 / τ)) *
        durfeeSeries (cexp (-(2 * π * I) / τ)) := by
  have hre : 0 < (-I * τ).re := by simpa only [neg_mul, neg_re, I_mul_re, neg_neg] using hτ
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (by
    intro h
    simp [h] at hre))
  have h := (eq_div_iff hs).mp (durfeeE_neg_inv hτ)
  calc
    durfeeSeries (cexp (2 * π * I * τ)) = cexp (π * I / 12 * τ) * durfeeE τ := by
      rw [durfeeE, ← mul_assoc, ← exp_add, show π * I / 12 * τ + -(2 * π * I * τ) / 24 = 0 by ring,
        exp_zero, one_mul]
    _ = cexp (π * I / 12 * τ) * (durfeeE (-1 / τ) * (-I * τ) ^ (1 / 2 : ℂ)) := by rw [h]
    _ = _ := by
      rw [durfeeE, show 2 * π * I * (-1 / τ) = -(2 * π * I) / τ by ring,
        show -(-(2 * π * I) / τ) / 24 = π * I / 12 * (1 / τ) by ring, mul_add, exp_add]
      ring

end EulerianModularity
