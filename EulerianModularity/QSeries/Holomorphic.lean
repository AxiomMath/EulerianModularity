/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Rectangle
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphy of the Eulerian series

The series `P`, `G` and `H` converge locally uniformly on the unit disk, by comparison with
`∑ r^{n²}` [proof of Theorem 1.1, Section 5.3], so they are holomorphic there; hence `E`, `g` and
`h` are holomorphic on the upper half-plane.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

private theorem differentiableOn_qPochhammer (n : ℕ) :
    Differentiable ℂ (fun q : ℂ => qPochhammer q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [qPochhammer_succ]
    exact ih.mul ((differentiable_id.pow (n + 1)).const_sub 1)

private theorem nat_le_square (n : ℕ) : n ≤ n ^ 2 := by
  cases n <;> simp [pow_two]

private theorem differentiableOn_qSeriesTerms (d : ℕ) {e : ℕ → ℕ} (he : ∀ n, n ^ 2 ≤ e n) :
    DifferentiableOn ℂ (fun q : ℂ => ∑' n, q ^ e n / qPochhammer q n ^ d) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨r, hqr, hr⟩ := exists_between hq'
  obtain ⟨c, hc, hl⟩ := exists_pos_le_norm_qPochhammer hr
  have hpos : 0 ≤ r := (norm_nonneg _).trans hqr.le
  have hg : Summable (fun n : ℕ => (c ^ d)⁻¹ * r ^ n) :=
    (summable_geometric_of_norm_lt_one (x := r) (by simpa [abs_of_nonneg hpos] using hr)).mul_left _
  have hs : Summable (fun n : ℕ => (c ^ d)⁻¹ * r ^ (n ^ 2)) :=
    hg.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpos hr.le (nat_le_square n)) (by positivity)
  let f (n : ℕ) (z : ℂ) := z ^ e n / qPochhammer z n ^ d
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      ‖f n z‖ ≤ (c ^ d)⁻¹ * r ^ (n ^ 2) := by
    have hz' : ‖z‖ ≤ r := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    exact norm_pow_div_qPochhammer_pow_le hz' hr.le hc (he n) (hl z hz' n)
  have hterm (n : ℕ) : DifferentiableOn ℂ (f n) (Metric.ball 0 r) := by
    apply (differentiable_id.pow (e n)).differentiableOn.div
      ((differentiableOn_qPochhammer n).pow d).differentiableOn
    intro z hz
    have hz' : ‖z‖ ≤ r := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    exact pow_ne_zero d (norm_ne_zero_iff.mp ((hc.trans_le (hl z hz' n)).ne'))
  have hu := tendstoUniformlyOn_tsum_nat hs hnorm
  have hd : DifferentiableOn ℂ (fun z => ∑' n, f n z) (Metric.ball 0 r) :=
    hu.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun N => DifferentiableOn.fun_sum fun n (_ : n ∈ Finset.range N) => hterm n)
      Metric.isOpen_ball
  have hmem : q ∈ Metric.ball (0 : ℂ) r := by simpa only [Metric.mem_ball,
      dist_zero_right] using hqr
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

theorem differentiableOn_durfeeSeries : DifferentiableOn ℂ (durfeeSeries : ℂ → ℂ) (Metric.ball 0 1)
    := by
  exact differentiableOn_qSeriesTerms 2 (fun _ => le_rfl)

theorem differentiableOn_rogersRamanujanG :
    DifferentiableOn ℂ (rogersRamanujanG : ℂ → ℂ) (Metric.ball 0 1) := by
  unfold rogersRamanujanG
  simpa only [pow_one] using differentiableOn_qSeriesTerms 1 (e := fun n => n ^ 2) (fun _ => le_rfl)

theorem differentiableOn_rogersRamanujanH :
    DifferentiableOn ℂ (rogersRamanujanH : ℂ → ℂ) (Metric.ball 0 1) := by
  unfold rogersRamanujanH
  simpa only [pow_one] using
    differentiableOn_qSeriesTerms 1 (e := fun n => n ^ 2 + n) (fun _ => by omega)

private theorem exp_period_mem_unitDisk {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (2 * π * I * τ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero,
    add_zero, zero_sub]
  have := Real.pi_pos
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hτ]

private theorem differentiableOn_exp_period_comp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (fun τ : ℂ => f (cexp (2 * π * I * τ))) {τ : ℂ | 0 < τ.im} := by
  have h : Differentiable ℂ (fun τ : ℂ => cexp (2 * π * I * τ)) :=
    (differentiable_id.const_mul (2 * π * I : ℂ)).cexp
  exact hf.comp h.differentiableOn fun _ hτ => exp_period_mem_unitDisk hτ

theorem differentiableOn_durfeeE : DifferentiableOn ℂ durfeeE {τ : ℂ | 0 < τ.im} := by
  exact (((differentiable_id.const_mul (2 * π * I : ℂ)).neg.div_const
      (24 : ℂ)).cexp).differentiableOn.mul
    (differentiableOn_exp_period_comp differentiableOn_durfeeSeries)

theorem differentiableOn_normalizedG : DifferentiableOn ℂ normalizedG {τ : ℂ | 0 < τ.im} := by
  exact (((differentiable_id.const_mul (2 * π * I : ℂ)).neg.div_const
      (60 : ℂ)).cexp).differentiableOn.mul
    (differentiableOn_exp_period_comp differentiableOn_rogersRamanujanG)

theorem differentiableOn_normalizedH : DifferentiableOn ℂ normalizedH {τ : ℂ | 0 < τ.im} := by
  exact ((((differentiable_id.const_mul (2 * π * I : ℂ)).const_mul 11).div_const
    (60 : ℂ)).cexp).differentiableOn.mul
        (differentiableOn_exp_period_comp differentiableOn_rogersRamanujanH)

/-- The product formula `P(q) (q)_n → 1` for complex `‖q‖ < 1` [(1.4)]. -/
theorem tendsto_durfeeSeries_mul_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n => durfeeSeries q * qPochhammer q n) atTop (𝓝 1) := by
  obtain ⟨p, hp, ht⟩ := exists_ne_zero_tendsto_qPochhammer hq
  rw [durfeeSeries_eq_inv_of_tendsto_qPochhammer hq hp ht]
  simpa only [inv_mul_cancel₀ hp] using tendsto_const_nhds.mul ht (a := p⁻¹)

end EulerianModularity
