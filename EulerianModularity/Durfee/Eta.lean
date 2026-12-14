/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Durfee.Modularity
public import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# The Dedekind eta function

By the product formula (1.4), `E(τ) = 1/η(τ)` with Mathlib's `ModularForm.eta`, so taking
reciprocals in Theorem 1.1 recovers Dedekind's transformation laws (1.5)
[remark after Theorem 1.1]. These are consequences of Theorem 1.1, not inputs to it.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

/-- `E(τ) = 1/η(τ)` on the upper half-plane. -/
theorem durfeeE_eq_inv_eta {τ : ℂ} (hτ : 0 < τ.im) : durfeeE τ = (ModularForm.eta τ)⁻¹ := by
  let q := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one (by norm_num) hτ
  have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
    simp only [norm_pow]
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hq)
  have hprod : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
    simpa only [sub_eq_add_neg] using
      (multipliable_one_add_of_summable (f := fun n : ℕ => -q ^ (n + 1))
        (by simpa only [norm_neg] using hsum))
  have hlim : Tendsto (qPochhammer q) atTop (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))) :=
    hprod.hasProd.tendsto_prod_nat
  have hp := tendsto_nhds_unique (tendsto_const_nhds.mul hlim)
    (tendsto_durfeeSeries_mul_qPochhammer hq)
  have hqeq : q = cexp (2 * π * I * τ) := by simp [q, Function.Periodic.qParam]
  apply eq_inv_of_mul_eq_one_left
  calc
    durfeeE τ * ModularForm.eta τ =
        (cexp (-(2 * π * I * τ) / 24) * cexp (2 * π * I * τ / 24)) *
          (durfeeSeries q * ∏' n : ℕ, (1 - q ^ (n + 1))) := by
      rw [durfeeE, ← hqeq, ModularForm.eta]
      exact mul_mul_mul_comm _ _ _ _
    _ = 1 := by
      rw [hp, mul_one, ← exp_add, neg_div, neg_add_cancel, exp_zero]

/-- `η(τ + 1) = e^{πi/12} η(τ)` [(1.5)]. -/
theorem eta_add_one_of_durfee {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (τ + 1) = cexp (π * I / 12) * ModularForm.eta τ := by
  have hτ' : 0 < (τ + 1).im := by simpa only [add_im, one_im, add_zero] using hτ
  have h := congrArg (fun z : ℂ => z⁻¹) (durfeeE_add_one τ)
  rw [durfeeE_eq_inv_eta hτ, durfeeE_eq_inv_eta hτ'] at h
  simpa only [mul_inv, neg_div, exp_neg, inv_inv] using h

/-- `η(-1/τ) = √(-iτ) η(τ)` [(1.5)], deduced from Theorem 1.1. -/
theorem eta_neg_inv_of_durfee {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  have hτ' : 0 < (-1 / τ).im := by
    simpa only [neg_div, one_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  have h := congrArg (fun z : ℂ => z⁻¹) (durfeeE_neg_inv hτ)
  rw [durfeeE_eq_inv_eta hτ, durfeeE_eq_inv_eta hτ'] at h
  simpa only [inv_div, div_inv_eq_mul, inv_inv] using h

end EulerianModularity
