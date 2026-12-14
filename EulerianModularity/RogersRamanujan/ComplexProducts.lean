/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Holomorphic
import EulerianModularity.RogersRamanujan.Bilateral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Rogers–Ramanujan products on the complex unit disk

On every smaller closed disk the denominator factors differ from `1` by a summable geometric
bound. Their product is nonzero, so the reciprocal products converge locally uniformly. The
identity theorem then extends the real product identities to the complex disk.
-/

public noncomputable section

namespace EulerianModularity

open Filter Topology

private def rrFactor (a b m : ℕ) (q : ℂ) : ℂ :=
  (1 - q ^ (5 * m + a)) * (1 - q ^ (5 * m + b))

private def rrDenominator (a b : ℕ) (q : ℂ) : ℂ :=
  ∏' m, rrFactor a b m q

private theorem one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    1 - q ^ n ≠ 0 := by
  have hlt : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hn
  intro h
  have he := (sub_eq_zero.mp h).symm
  simp [he] at hlt

private theorem differentiable_rrFactor (a b m : ℕ) : Differentiable ℂ (rrFactor a b m) :=
  ((differentiable_id.pow _).const_sub 1).mul ((differentiable_id.pow _).const_sub 1)

private theorem norm_rrFactor_sub_one_le {r : ℝ} (hr : r ≤ 1) {q : ℂ} (hq : ‖q‖ ≤ r)
    (a b m : ℕ) : ‖rrFactor a b m q - 1‖ ≤ 3 * r ^ m := by
  have hr₀ := (norm_nonneg q).trans hq
  have hpow (c : ℕ) : ‖q ^ (5 * m + c)‖ ≤ r ^ m := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
      (pow_le_pow_of_le_one hr₀ hr (by omega))
  have he : rrFactor a b m q - 1 =
      -(q ^ (5 * m + a)) - q ^ (5 * m + b) + q ^ (5 * m + a) * q ^ (5 * m + b) := by
    unfold rrFactor
    ring
  rw [he]
  calc
    _ ≤ ‖-(q ^ (5 * m + a)) - q ^ (5 * m + b)‖ + ‖q ^ (5 * m + a) * q ^ (5 * m + b)‖ :=
      norm_add_le _ _
    _ ≤ (‖q ^ (5 * m + a)‖ + ‖q ^ (5 * m + b)‖) + ‖q ^ (5 * m + a)‖ := by
      refine add_le_add (by simpa only [norm_neg] using norm_sub_le (-(q ^ (5 * m + a))) _) ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hpow b).trans (pow_le_one₀ hr₀ hr))
    _ ≤ 3 * r ^ m := by linarith [hpow a, hpow b]

private theorem summable_rrBound {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Summable fun m : ℕ => 3 * r ^ m :=
  (summable_geometric_of_norm_lt_one (x := r) (by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀]
    using hr)).mul_left 3

private theorem rrDenominator_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {q : ℂ}
    (hq : ‖q‖ < 1) : rrDenominator a b q ≠ 0 := by
  have hn (m : ℕ) : rrFactor a b m q ≠ 0 :=
    mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
  have hs : Summable fun m => ‖rrFactor a b m q - 1‖ :=
    (summable_rrBound (norm_nonneg q) hq).of_nonneg_of_le (fun _ => norm_nonneg _) fun m =>
      norm_rrFactor_sub_one_le hq.le le_rfl a b m
  simpa only [rrDenominator, add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable (f := fun m => rrFactor a b m q - 1)
      (fun m => by simpa only [add_sub_cancel] using hn m) hs

private theorem tendstoUniformlyOn_rrDenominator (a b : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    TendstoUniformlyOn (fun n q => ∏ m ∈ Finset.range n, rrFactor a b m q)
      (rrDenominator a b) atTop (Metric.closedBall 0 r) := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ q ∈ Metric.closedBall (0 : ℂ) r,
      ‖rrFactor a b m q - 1‖ ≤ 3 * r ^ m :=
    Eventually.of_forall fun m q hq => norm_rrFactor_sub_one_le hr.le
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq) a b m
  have h := Summable.hasProdUniformlyOn_nat_one_add (f := fun m q => rrFactor a b m q - 1)
    (isCompact_closedBall (0 : ℂ) r) (summable_rrBound hr₀ hr) he
    (fun m => ((differentiable_rrFactor a b m).sub_const 1).continuous.continuousOn)
  unfold rrDenominator
  simpa only [add_sub_cancel] using h.tendstoUniformlyOn_finsetRange

private theorem tendstoLocallyUniformlyOn_rrDenominator (a b : ℕ) :
    TendstoLocallyUniformlyOn (fun n q => ∏ m ∈ Finset.range n, rrFactor a b m q)
      (rrDenominator a b) atTop (Metric.ball 0 1) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun q hq => ?_
  obtain ⟨r, hqr, hr⟩ := exists_between (show ‖q‖ < 1 by simpa using hq)
  refine ⟨Metric.closedBall 0 r, mem_nhdsWithin_of_mem_nhds ?_,
    tendstoUniformlyOn_rrDenominator a b ((norm_nonneg q).trans hqr.le) hr⟩
  exact Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball 0 r by simpa using hqr))
    Metric.ball_subset_closedBall

private theorem differentiableOn_rrDenominator (a b : ℕ) :
    DifferentiableOn ℂ (rrDenominator a b) (Metric.ball 0 1) :=
  (tendstoLocallyUniformlyOn_rrDenominator a b).differentiableOn
    (.of_forall fun _ => (Differentiable.fun_finsetProd fun m _ =>
      differentiable_rrFactor a b m).differentiableOn) Metric.isOpen_ball

private theorem eqOn_unitDisk_of_eqOn_real {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (heq : ∀ x : ℝ, 0 < x → x < 1 → f x = g x) : Set.EqOn f g (Metric.ball 0 1) := by
  have hne : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioi]; exact le_rfl)
  have hpos : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, x < 1 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one)
  have ht : Tendsto Complex.ofReal (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact hpos.mono fun x hx => by simpa using hx.ne'
  exact (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball 0 1).isPreconnected (by simp)
    (ht.frequently ((hpos.and hlt).mono fun x hx => heq x hx.1 hx.2).frequently)

private theorem tendstoLocallyUniformlyOn_rrProduct {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {f : ℂ → ℂ} {g : ℝ → ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfg : ∀ x : ℝ, (g x : ℂ) = f x)
    (hreal : ∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
        ((1 - x ^ (5 * m + a)) * (1 - x ^ (5 * m + b)))⁻¹) atTop (𝓝 (g x))) :
    TendstoLocallyUniformlyOn (fun n (q : ℂ) => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + a)) * (1 - q ^ (5 * m + b)))⁻¹) f atTop (Metric.ball 0 1) := by
  have hd := differentiableOn_rrDenominator a b
  have hn (q : ℂ) (hq : q ∈ Metric.ball 0 1) : rrDenominator a b q ≠ 0 :=
    rrDenominator_ne_zero ha hb (by simpa using hq)
  have ht := (tendstoLocallyUniformlyOn_rrDenominator a b).fun_inv₀ hd.continuousOn hn
  have hp : TendstoLocallyUniformlyOn (fun n (q : ℂ) => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + a)) * (1 - q ^ (5 * m + b)))⁻¹)
      (fun q => (rrDenominator a b q)⁻¹) atTop (Metric.ball 0 1) := by
    simpa only [rrFactor, Finset.prod_inv_distrib] using ht
  refine hp.congr_right (eqOn_unitDisk_of_eqOn_real (hd.inv hn) hf fun x hx₀ hx₁ => ?_)
  have hx : (x : ℂ) ∈ Metric.ball 0 1 := by simpa [abs_of_pos hx₀] using hx₁
  have hc := (Complex.continuous_ofReal.tendsto (g x)).comp (hreal x hx₀ hx₁)
  rw [hfg] at hc
  exact tendsto_nhds_unique (hp.tendsto_at hx) (by simpa [Function.comp_def] using hc)

/-- The first Rogers–Ramanujan product (1.2) converges locally uniformly to `G` on the unit disk. -/
theorem tendstoLocallyUniformlyOn_prod_rogersRamanujanG :
    TendstoLocallyUniformlyOn (fun n (q : ℂ) => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + 1)) * (1 - q ^ (5 * m + 4)))⁻¹)
      rogersRamanujanG atTop (Metric.ball 0 1) :=
  tendstoLocallyUniformlyOn_rrProduct (by decide) (by decide) differentiableOn_rogersRamanujanG
    rogersRamanujanG_ofReal fun _ => tendsto_prod_rogersRamanujanG

/-- The second Rogers–Ramanujan product (1.3) converges locally uniformly to `H` on the unit disk.
-/
theorem tendstoLocallyUniformlyOn_prod_rogersRamanujanH :
    TendstoLocallyUniformlyOn (fun n (q : ℂ) => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + 2)) * (1 - q ^ (5 * m + 3)))⁻¹)
      rogersRamanujanH atTop (Metric.ball 0 1) :=
  tendstoLocallyUniformlyOn_rrProduct (by decide) (by decide) differentiableOn_rogersRamanujanH
    rogersRamanujanH_ofReal fun _ => tendsto_prod_rogersRamanujanH

/-- The first Rogers–Ramanujan identity (1.2) for complex `‖q‖ < 1`. -/
theorem tendsto_prod_rogersRamanujanG_complex {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + 1)) * (1 - q ^ (5 * m + 4)))⁻¹) atTop (𝓝 (rogersRamanujanG q)) :=
  tendstoLocallyUniformlyOn_prod_rogersRamanujanG.tendsto_at (by simpa using hq)

/-- The second Rogers–Ramanujan identity (1.3) for complex `‖q‖ < 1`. -/
theorem tendsto_prod_rogersRamanujanH_complex {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + 2)) * (1 - q ^ (5 * m + 3)))⁻¹) atTop (𝓝 (rogersRamanujanH q)) :=
  tendstoLocallyUniformlyOn_prod_rogersRamanujanH.tendsto_at (by simpa using hq)

end EulerianModularity
