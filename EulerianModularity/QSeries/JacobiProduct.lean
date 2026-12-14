/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Rectangle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Laurent series `L_q`

For `0 < q < 1` let `A_q(z) = ∑_{n ≥ 0} (-1)^n q^{n²/2} z^n / (q)_n` [(3.3)] and
`L_q(z) = A_q(z) A_q(1/z)` [(3.4)]. We prove the product formula
`A_q(z) = ∏_{j ≥ 0} (1 - z q^{j+1/2})` [Lemma 3.2 (1)] and the Laurent expansion
`L_q(z) = P(q) ∑_{k ∈ ℤ} (-1)^k q^{k²/2} z^k` [Lemma 3.2 (2), (3.5)], together with the product
form (4.1) of `L_q(q^{a-1/2} Y)`.

Throughout, `q^{n²/2}` is written `(√q)^{n²}`.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

/-- `A_q(z) = ∑_{n ≥ 0} (-1)^n q^{n²/2} z^n / (q)_n` [(3.3)]. -/
@[expose] def jacobiA (q : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * ((Real.sqrt q ^ (n ^ 2) : ℝ) : ℂ) / qPochhammer (q : ℂ) n * z ^ n

/-- `L_q(z) = A_q(z) A_q(1/z)` [(3.4)]. -/
@[expose] def jacobiL (q : ℝ) (z : ℂ) : ℂ :=
  jacobiA q z * jacobiA q z⁻¹

private abbrev jacobiCoeff (q : ℝ) (n : ℕ) : ℂ :=
  (-1) ^ n * ((Real.sqrt q ^ (n ^ 2) : ℝ) : ℂ) / qPochhammer (q : ℂ) n

private theorem summable_jacobiMajorant {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (R : ℝ) (hR : 0 ≤ R) : Summable (fun n : ℕ => c⁻¹ * Real.sqrt q ^ (n ^ 2) * R ^ n) := by
  have hq : ‖q‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  have hs : Tendsto (fun n : ℕ => q ^ n * (Real.sqrt q * R)) atTop (𝓝 0) := by
    simpa only [zero_mul]
        using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const (Real.sqrt q * R)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have he : (n + 1) ^ 2 = n ^ 2 + n * 2 + 1 := by ring
  rw [he, pow_add, pow_add (Real.sqrt q), Nat.mul_comm n 2, pow_mul (Real.sqrt q) 2,
    Real.sq_sqrt hq0.le, pow_one, pow_succ R]
  have hrw : c⁻¹ * (Real.sqrt q ^ (n ^ 2) * q ^ n * Real.sqrt q) * (R ^ n * R) =
      (q ^ n * (Real.sqrt q * R)) * (c⁻¹ * Real.sqrt q ^ (n ^ 2) * R ^ n) := by ring
  rw [hrw, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

private theorem norm_jacobiTerm_le {q c R : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hl : ∀ n, c ≤ qPochhammer q n) {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖jacobiCoeff q n * z ^ n‖ ≤ c⁻¹ * Real.sqrt q ^ (n ^ 2) * R ^ n := by
  have hp : 0 < qPochhammer q n := hc.trans_le (hl n)
  simp only [jacobiCoeff, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← qPochhammer_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q),
    Real.norm_of_nonneg hp.le]
  rw [div_eq_mul_inv, mul_comm (Real.sqrt q ^ (n ^ 2))]
  gcongr
  exact hl n

/-- The series for `A_q` is absolutely convergent at every complex argument. -/
theorem summable_norm_jacobiA {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖(-1) ^ n * ((Real.sqrt q ^ (n ^ 2) : ℝ) : ℂ) /
      qPochhammer (q : ℂ) n * z ^ n‖) := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_qPochhammer hq0 hq1
  exact (summable_jacobiMajorant (c := c) hq0 hq1 ‖z‖ (norm_nonneg z)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_jacobiTerm_le hq0 hc hl le_rfl)

/-- The series for `A_q` converges uniformly on every closed disk centered at zero. -/
theorem tendstoUniformlyOn_jacobiA {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N,
      (-1) ^ n * ((Real.sqrt q ^ (n ^ 2) : ℝ) : ℂ) / qPochhammer (q : ℂ) n * z ^ n)
      (jacobiA q) atTop (Metric.closedBall 0 R) := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_qPochhammer hq0 hq1
  unfold jacobiA
  refine tendstoUniformlyOn_tsum_nat (summable_jacobiMajorant (c := c) hq0 hq1 R hR) ?_
  intro n z hz
  exact norm_jacobiTerm_le hq0 hc hl (by simpa only [Metric.mem_closedBall,
      dist_zero_right] using hz) n

private theorem jacobiCoeff_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 - (q : ℂ) ^ (n + 1)) * jacobiCoeff q (n + 1) =
      -(Real.sqrt q : ℂ) * (q : ℂ) ^ n * jacobiCoeff q n := by
  have hn : qPochhammer (q : ℂ) n ≠ 0 := by
    rw [← qPochhammer_ofReal, ofReal_ne_zero]
    exact (qPochhammer_pos hq0 hq1 n).ne'
  have hf : 1 - (q : ℂ) ^ (n + 1) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero]
    exact (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))).ne'
  have he : (n + 1) ^ 2 = n ^ 2 + n * 2 + 1 := by ring
  have hp : Real.sqrt q ^ (n * 2) = q ^ n := by
    rw [Nat.mul_comm, pow_mul, Real.sq_sqrt hq0.le]
  simp only [jacobiCoeff, he, pow_add (Real.sqrt q), hp, ofReal_mul, ofReal_pow, pow_one,
    qPochhammer_succ (q : ℂ) n, pow_succ (-1 : ℂ) n]
  field_simp [hn, hf]

private theorem jacobiTerm_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (n : ℕ) :
    jacobiCoeff q (n + 1) * z ^ (n + 1) =
      jacobiCoeff q (n + 1) * ((q : ℂ) * z) ^ (n + 1) -
        (z * (Real.sqrt q : ℂ)) * (jacobiCoeff q n * ((q : ℂ) * z) ^ n) := by
  rw [mul_pow, mul_pow, pow_succ z]
  linear_combination (z ^ n * z) * jacobiCoeff_succ hq0 hq1 n

private theorem jacobiA_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    jacobiA q z = (1 - z * (Real.sqrt q : ℂ)) * jacobiA q ((q : ℂ) * z) := by
  let f (w : ℂ) (n : ℕ) := jacobiCoeff q n * w ^ n
  have hs (w : ℂ) : Summable (f w) := (summable_norm_jacobiA hq0 hq1 w).of_norm
  have hzero (w : ℂ) : f w 0 = 1 := by simp [f, jacobiCoeff]
  have htail (w : ℂ) : HasSum (fun n => f w (n + 1)) (jacobiA q w - 1) := by
    apply (hasSum_nat_add_iff (f := f w) 1).mpr
    simpa only [Finset.sum_range_one, hzero, sub_add_cancel, f, jacobiCoeff,
        jacobiA] using (hs w).hasSum
  have hsub
      := (htail ((q : ℂ) * z)).sub ((hs ((q : ℂ) * z)).hasSum.mul_left (z * (Real.sqrt q : ℂ)))
  have hh : (fun n => f ((q : ℂ) * z) (n + 1) - (z * (Real.sqrt q : ℂ)) * f ((q : ℂ) * z) n) =
      (fun n => f z (n + 1)) := funext fun n => (jacobiTerm_succ hq0 hq1 z n).symm
  rw [hh] at hsub
  have he : jacobiA q z - 1 = jacobiA q ((q : ℂ) * z) - 1 -
      z * (Real.sqrt q : ℂ) * jacobiA q ((q : ℂ) * z) := (htail z).unique hsub
  linear_combination he

private theorem jacobiA_zero (q : ℝ) : jacobiA q 0 = 1 := by
  unfold jacobiA
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private theorem tendsto_jacobiA_at_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (jacobiA q) (𝓝 0) (𝓝 1) := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_qPochhammer hq0 hq1
  rw [← jacobiA_zero q]
  apply tendsto_tsum_of_dominated_convergence (summable_jacobiMajorant (c
      := c) hq0 hq1 1 zero_le_one)
  · intro n
    exact (continuous_const.mul (continuous_id.pow n)).continuousAt
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz n
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact norm_jacobiTerm_le hq0 hc hl hz'.le n

private theorem jacobiA_eq_prod_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (m : ℕ) :
    jacobiA q z = (∏ j ∈ Finset.range m, (1 - z * ((q ^ j * Real.sqrt q : ℝ) : ℂ))) *
      jacobiA q ((q : ℂ) ^ m * z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.prod_range_succ, jacobiA_mul_q hq0 hq1 ((q : ℂ) ^ m * z)]
    push_cast
    rw [pow_succ', mul_assoc ((q : ℂ)) ((q : ℂ) ^ m) z]
    ring

/-- **Lemma 3.2 (1).** `A_q(z) = ∏_{j ≥ 0} (1 - z q^{j+1/2})`, as a limit of partial products. -/
theorem tendsto_prod_jacobiA {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m, (1 - z * ((q ^ j * Real.sqrt q : ℝ) : ℂ)))
      atTop (𝓝 (jacobiA q z)) := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  have ht : Tendsto (fun m : ℕ => (q : ℂ) ^ m * z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z
  have ht' : Tendsto (fun m : ℕ => jacobiA q ((q : ℂ) ^ m * z)) atTop (𝓝 1) :=
    (tendsto_jacobiA_at_zero hq0 hq1).comp ht
  have hne : ∀ᶠ m in atTop, jacobiA q ((q : ℂ) ^ m * z) ≠ 0 :=
    ht'.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
  have hd : Tendsto (fun m : ℕ => jacobiA q z / jacobiA q ((q : ℂ) ^ m * z)) atTop
      (𝓝 (jacobiA q z)) := by
    have hd' := tendsto_const_nhds (x := jacobiA q z) |>.div ht' (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [div_one] at hd'
    exact hd'
  refine hd.congr' ?_
  filter_upwards [hne] with m hm
  exact (div_eq_iff hm).mpr (jacobiA_eq_prod_mul hq0 hq1 z m)

private abbrev jacobiProductTerm (q : ℝ) (p : ℕ × ℕ) (z : ℂ) : ℂ :=
  (jacobiCoeff q p.1 * z ^ p.1) * (jacobiCoeff q p.2 * z⁻¹ ^ p.2)

private theorem hasSum_jacobiProductTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasSum (fun p => jacobiProductTerm q p z) (jacobiL q z) := by
  let f (w : ℂ) (n : ℕ) := jacobiCoeff q n * w ^ n
  have h (w : ℂ) : Summable (fun n => ‖f w n‖) := summable_norm_jacobiA hq0 hq1 w
  have ha (w : ℂ) : HasSum (f w) (jacobiA q w) := by
    simpa only [jacobiA, f, jacobiCoeff] using (h w).of_norm.hasSum
  exact (ha z).mul (ha z⁻¹) ((h z).mul_norm (h z⁻¹)).of_norm

/-- The termwise product of the two series defining `L_q` converges uniformly on closed annuli
of positive inner radius, with a summable bound independent of `z`. -/
theorem tendstoUniformlyOn_jacobiProduct {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) => fun z : ℂ => ∑ p ∈ s,
      (((-1) ^ p.1 * ((Real.sqrt q ^ (p.1 ^ 2) : ℝ) : ℂ) / qPochhammer (q : ℂ) p.1) * z ^ p.1) *
      (((-1) ^ p.2 * ((Real.sqrt q ^ (p.2 ^ 2) : ℝ) : ℂ) / qPochhammer (q : ℂ) p.2) * z⁻¹ ^ p.2))
      (jacobiL q) atTop {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_qPochhammer hq0 hq1
  let b (s : ℝ) (n : ℕ) := c⁻¹ * Real.sqrt q ^ (n ^ 2) * s ^ n
  have hb (s : ℝ) (hs : 0 ≤ s) : Summable (fun n => ‖b s n‖) := by
    simpa only [show ∀ n,
        ‖b s n‖ = b s n from fun n => Real.norm_of_nonneg (by dsimp [b]; positivity)]
      using summable_jacobiMajorant (c := c) hq0 hq1 s hs
  have hmajor := (hb R hR).mul_norm (hb r⁻¹ (inv_nonneg.mpr hr.le))
  have hbound (p : ℕ × ℕ) (z : ℂ) (hz : z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
      ‖jacobiProductTerm q p z‖ ≤ ‖b R p.1 * b r⁻¹ p.2‖ := by
    have hzinv : ‖z⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ hr hz.1
    refine (norm_mul _ _).le.trans ((mul_le_mul (norm_jacobiTerm_le hq0 hc hl hz.2 p.1)
      (norm_jacobiTerm_le hq0 hc hl hzinv p.2) (norm_nonneg _) (by positivity)).trans ?_)
    exact le_abs_self _
  have hu := tendstoUniformlyOn_tsum hmajor hbound
  have hlimit : (fun z => ∑' p, jacobiProductTerm q p z) = jacobiL q :=
    funext fun z => (hasSum_jacobiProductTerm hq0 hq1 z).tsum_eq
  rwa [hlimit] at hu

private abbrev diagonalIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private def diagonalNonneg (k : ℕ) : ℕ ≃ {p : ℕ × ℕ // diagonalIndex p = (k : ℤ)} where
  toFun n := ⟨(n + k, n), by change ((n + k : ℕ) : ℤ) - n = k; omega⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m, n⟩, h⟩
    change (m : ℤ) - n = k at h
    apply Subtype.ext
    exact Prod.ext (by change n + k = m; omega) rfl

private def diagonalNeg (k : ℕ) : ℕ ≃ {p : ℕ × ℕ // diagonalIndex p = -(k : ℤ)} where
  toFun n := ⟨(n, n + k), by change (n : ℤ) - ((n + k : ℕ) : ℤ) = -(k : ℤ); omega⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m, n⟩, h⟩
    change (m : ℤ) - n = -(k : ℤ) at h
    apply Subtype.ext
    exact Prod.ext rfl (by change m + k = n; omega)

private theorem jacobiTerm_diagonal {q : ℝ} (hq0 : 0 < q) {z : ℂ} (hz : z ≠ 0) (n k : ℕ) :
    (jacobiCoeff q (n + k) * z ^ (n + k)) * (jacobiCoeff q n * z⁻¹ ^ n) =
      ((-1 : ℂ) ^ k * ((Real.sqrt q ^ (k ^ 2) : ℝ) : ℂ) * z ^ k) * (rectangleTerm q n k : ℂ) := by
  have hpow : (n + k) ^ 2 + n ^ 2 = k ^ 2 + 2 * (n * (n + k)) := by ring
  have hsq : (Real.sqrt q ^ 2 : ℝ) = q := Real.sq_sqrt hq0.le
  have hn : z ^ n ≠ 0 := pow_ne_zero n hz
  have hsign : (-1 : ℂ) ^ (n + k) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ k := by
    rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hzpow : z ^ (n + k) * z⁻¹ ^ n = z ^ k := by
    rw [pow_add, inv_pow, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  have hroot : Real.sqrt q ^ ((n + k) ^ 2) * Real.sqrt q ^ (n ^ 2) =
      Real.sqrt q ^ (k ^ 2) * q ^ (n * (n + k)) := by
    rw [← pow_add, hpow, pow_add, pow_mul, hsq]
  simp only [jacobiCoeff, rectangleTerm, ofReal_div, ofReal_mul, ofReal_pow, qPochhammer_ofReal]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((-1 : ℂ) ^ (n + k) * (-1) ^ n) *
        (((Real.sqrt q : ℂ) ^ ((n + k) ^ 2)) * (Real.sqrt q : ℂ) ^ (n ^ 2)) *
        (z ^ (n + k) * z⁻¹ ^ n) * (qPochhammer (q : ℂ) (n + k))⁻¹ *
        (qPochhammer (q : ℂ) n)⁻¹ := by ring
    _ = _ := by
      rw [hsign, hzpow, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, hroot, ofReal_mul, ofReal_pow,
        ofReal_pow]
      ring

private theorem hasSum_jacobiDiagonal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0)
    (k : ℕ) : HasSum (fun n : ℕ =>
      (jacobiCoeff q (n + k) * z ^ (n + k)) * (jacobiCoeff q n * z⁻¹ ^ n))
      (((-1 : ℂ) ^ k * ((Real.sqrt q ^ (k ^ 2) : ℝ) : ℂ) * z ^ k) * (durfeeSeries q : ℂ)) := by
  simp only [jacobiTerm_diagonal hq0 hz]
  simpa only [durfeeSeries_ofReal] using
    (Complex.hasSum_ofReal.mpr (hasSum_rectangleTerm hq0 hq1 k)).mul_left
      ((-1 : ℂ) ^ k * ((Real.sqrt q ^ (k ^ 2) : ℝ) : ℂ) * z ^ k)

/-- **Lemma 3.2 (2).** For `z ≠ 0`, `L_q(z) = P(q) ∑_{k ∈ ℤ} (-1)^k q^{k²/2} z^k`; equivalently
`[z^k] L_q = (-1)^k q^{k²/2} P(q)` for every integer `k` [(3.5)]. -/
theorem hasSum_jacobiL {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * ((Real.sqrt q ^ (k ^ 2) : ℝ) : ℂ) * z ^ k *
      (durfeeSeries q : ℂ)) (jacobiL q z) := by
  let f (w : ℂ) (n : ℕ) := jacobiCoeff q n * w ^ n
  have hs := (hasSum_jacobiProductTerm hq0 hq1 z).tsum_fiberwise diagonalIndex
  refine (show HasSum _ (jacobiL q z) from hs).congr_fun ?_
  intro k
  have hf (k : ℤ) : ∑' p : {p : ℕ × ℕ // diagonalIndex p = k}, f z p.1.1 * f z⁻¹ p.1.2 =
      (-1 : ℂ) ^ k * ((Real.sqrt q ^ (k ^ 2) : ℝ) : ℂ) * z ^ k * (durfeeSeries q : ℂ) := by
    by_cases hk : 0 ≤ k
    · rw [Int.eq_natAbs_of_nonneg hk]
      have hn := hasSum_jacobiDiagonal hq0 hq1 hz k.natAbs
      have hd := (diagonalNonneg k.natAbs).hasSum_iff.mp
        (show HasSum ((fun p : {p : ℕ × ℕ // diagonalIndex p = (k.natAbs : ℤ)} =>
          f z p.1.1 * f z⁻¹ p.1.2) ∘ diagonalNonneg k.natAbs) _ from hn)
      simpa only [← Nat.cast_pow, zpow_natCast] using hd.tsum_eq
    · have hkk : k = -(k.natAbs : ℤ) := by omega
      rw [hkk]
      have hn := hasSum_jacobiDiagonal hq0 hq1 (inv_ne_zero hz) k.natAbs
      have hn' : HasSum (fun n => f z n * f z⁻¹ (n + k.natAbs))
          (((-1 : ℂ) ^ k.natAbs * ((Real.sqrt q ^ (k.natAbs ^ 2) : ℝ) : ℂ) * z⁻¹ ^ k.natAbs) *
            (durfeeSeries q : ℂ)) := by
        convert hn using 1
        funext n
        simp only [f, inv_inv, mul_comm (jacobiCoeff q (n + k.natAbs) * z⁻¹ ^ (n + k.natAbs))]
      have hd := (diagonalNeg k.natAbs).hasSum_iff.mp
        (show HasSum ((fun p : {p : ℕ × ℕ // diagonalIndex p = -(k.natAbs : ℤ)} =>
          f z p.1.1 * f z⁻¹ p.1.2) ∘ diagonalNeg k.natAbs) _ from hn')
      simp only [neg_sq, zpow_neg, ← Nat.cast_pow, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      exact hd.tsum_eq
  exact (hf k).symm

/-- The product form (4.1):
`L_q(q^{a-1/2} Y) = ∏_{j ≥ 0} (1 - Y q^{j+a}) (1 - Y^{-1} q^{j+1-a})`. -/
theorem tendsto_prod_jacobiL {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℝ) {Y : ℂ} (hY : Y ≠ 0) :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m,
        ((1 - Y * ((q ^ ((j : ℝ) + a) : ℝ) : ℂ)) * (1 - Y⁻¹ * ((q ^ ((j : ℝ) + 1 - a) : ℝ) : ℂ))))
      atTop (𝓝 (jacobiL q (((q ^ (a - 1 / 2) : ℝ) : ℂ) * Y))) := by
  let Z := ((q ^ (a - 1 / 2) : ℝ) : ℂ) * Y
  change Tendsto _ atTop (𝓝 (jacobiL q Z))
  have he (j : ℕ) : Z * ((q ^ j * Real.sqrt q : ℝ) : ℂ) = Y * ((q ^ ((j : ℝ) + a) : ℝ) : ℂ) := by
    dsimp [Z]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hq0]
    rw [mul_comm (((q ^ (a - 1 / 2) : ℝ) : ℂ)) Y, mul_assoc, ← ofReal_mul,
      ← Real.rpow_add hq0]
    rw [show a - 1 / 2 + ((j : ℝ) + 1 / 2) = j + a by ring]
  have hbase : ((q ^ (a - 1 / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq0 _).ne'
  have hZ : Z⁻¹ = Y⁻¹ * ((q ^ (a - 1 / 2) : ℝ) : ℂ)⁻¹ := by
    rw [← one_div Z, div_eq_iff (mul_ne_zero hbase hY)]
    rw [mul_assoc, ← mul_assoc (((q ^ (a - 1 / 2) : ℝ) : ℂ)⁻¹), inv_mul_cancel₀ hbase, one_mul,
      inv_mul_cancel₀ hY]
  have hf (j : ℕ) : Z⁻¹ * ((q ^ j * Real.sqrt q : ℝ) : ℂ) =
      Y⁻¹ * ((q ^ ((j : ℝ) + 1 - a) : ℝ) : ℂ) := by
    rw [hZ, ← ofReal_inv, ← Real.rpow_neg hq0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_add hq0, mul_assoc, ← ofReal_mul, ← Real.rpow_add hq0]
    rw [show -(a - 1 / 2) + ((j : ℝ) + 1 / 2) = j + 1 - a by ring]
  simpa only [jacobiL, he, hf, ← Finset.prod_mul_distrib, Pi.mul_apply] using
    (tendsto_prod_jacobiA hq0 hq1 Z).mul (tendsto_prod_jacobiA hq0 hq1 Z⁻¹)

end EulerianModularity
