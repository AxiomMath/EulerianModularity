/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Bounds for the `q`-Pochhammer symbol and convergence of the Eulerian series

For `0 < q < 1` the products `(q)_n` decrease to a positive limit, so they are bounded below by
a positive constant independent of `n` [Section 3 of the manuscript, opening paragraph]. The
same holds uniformly for complex `q` with `‖q‖ ≤ r < 1` [proof of Theorem 1.1, Section 5.3].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Filter Topology

theorem qPochhammer_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < qPochhammer q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ]
    exact mul_pos ih (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)))

theorem qPochhammer_antitone {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Antitone (qPochhammer q) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [qPochhammer_succ]
  exact mul_le_of_le_one_right (qPochhammer_pos hq0 hq1 n).le (sub_le_self _ (by positivity))

theorem qPochhammer_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : qPochhammer q n ≤ 1 := by
  simpa only [qPochhammer_zero] using qPochhammer_antitone hq0 hq1 (Nat.zero_le n)

/-- The partial Pochhammer products converge to a nonzero infinite product inside the unit disk. -/
theorem exists_ne_zero_tendsto_qPochhammer {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ p ≠ 0, Tendsto (qPochhammer q) atTop (𝓝 p) := by
  have hs : Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
    simpa only [norm_neg, norm_pow, pow_succ, norm_mul] using
      (summable_geometric_of_norm_lt_one (x := ‖q‖) (by simpa using hq)).mul_right ‖q‖
  have hn (n : ℕ) : 1 + -(q ^ (n + 1)) ≠ 0 := by
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    intro h
    have he : q ^ (n + 1) = 1 := by linear_combination -h
    simp [he] at hlt
  refine ⟨∏' n : ℕ, (1 + -(q ^ (n + 1))), tprod_one_add_ne_zero_of_summable hn hs, ?_⟩
  change Tendsto (fun n => ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))) atTop _
  simpa only [sub_eq_add_neg] using (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat

/-- For `0 < q < 1` the products `(q)_n` are bounded below by a positive constant. -/
theorem exists_pos_le_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ c > 0, ∀ n, c ≤ qPochhammer q n := by
  obtain ⟨p, hp,
      ht⟩ := exists_ne_zero_tendsto_qPochhammer (q := q) (by simpa [abs_of_pos hq0] using hq1)
  have hpn : 0 ≤ p
      := ge_of_tendsto ht (Eventually.of_forall fun n => (qPochhammer_pos hq0 hq1 n).le)
  refine ⟨p, lt_of_le_of_ne hpn (Ne.symm hp), fun n => le_of_tendsto ht ?_⟩
  exact (eventually_ge_atTop n).mono fun _ hm => qPochhammer_antitone hq0 hq1 hm

/-- The real Pochhammer products bound the norms of the complex products from below. -/
theorem qPochhammer_le_norm_qPochhammer {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : r ≤ 1)
    {q : 𝕜} (hq : ‖q‖ ≤ r) (n : ℕ) : qPochhammer r n ≤ ‖qPochhammer q n‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, qPochhammer_succ, norm_mul]
    refine mul_le_mul ih ?_ (sub_nonneg.mpr (pow_le_one₀ hr0 hr)) (norm_nonneg _)
    calc
      1 - r ^ (n + 1) ≤ 1 - ‖q ^ (n + 1)‖ := by
        rw [norm_pow]
        exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hq _) _
      _ ≤ ‖1 - q ^ (n + 1)‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (q ^ (n + 1))

/-- A positive lower bound uniform in the product length and in a norm ball of radius less
than one. -/
theorem exists_pos_le_norm_qPochhammer_rclike (𝕜 : Type*) [RCLike 𝕜] {r : ℝ} (hr : r < 1) :
    ∃ c > 0, ∀ q : 𝕜, ‖q‖ ≤ r → ∀ n, c ≤ ‖qPochhammer q n‖ := by
  let s := max r (1 / 2)
  have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right ..)
  have hs1 : s < 1 := max_lt hr (by norm_num)
  obtain ⟨c, hc, hl⟩ := exists_pos_le_qPochhammer hs0 hs1
  exact ⟨c, hc, fun q hq n => (hl n).trans
    (qPochhammer_le_norm_qPochhammer hs1.le (hq.trans (le_max_left ..)) n)⟩

/-- For `‖q‖ ≤ r < 1` the products `‖(q)_n‖` are bounded below by a positive constant,
uniformly in `q` and `n`. -/
theorem exists_pos_le_norm_qPochhammer {r : ℝ} (hr : r < 1) :
    ∃ c > 0, ∀ q : ℂ, ‖q‖ ≤ r → ∀ n, c ≤ ‖qPochhammer q n‖ :=
  exists_pos_le_norm_qPochhammer_rclike ℂ hr

/-- Termwise estimate for powers of the Pochhammer denominator on a closed disk. -/
theorem norm_pow_div_qPochhammer_pow_le {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} {r c : ℝ}
    (hq : ‖q‖ ≤ r) (hr : r ≤ 1) (hc : 0 < c) {n d e b : ℕ} (he : b ≤ e)
    (hn : c ≤ ‖qPochhammer q n‖) :
    ‖q ^ e / qPochhammer q n ^ d‖ ≤ (c ^ d)⁻¹ * r ^ b := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hq
  rw [norm_div, norm_pow, norm_pow, div_eq_mul_inv, mul_comm ((c ^ d)⁻¹)]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans (pow_le_pow_of_le_one hr0 hr he)
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hn _)

private theorem summable_qSeriesTerms {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (d : ℕ) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable (fun n => q ^ e n / qPochhammer q n ^ d) := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_norm_qPochhammer_rclike 𝕜 hq
  have hs := summable_geometric_of_norm_lt_one (x := ‖q‖) (by simpa using hq)
  exact (hs.mul_left ((c ^ d)⁻¹)).of_norm_bounded fun n =>
    norm_pow_div_qPochhammer_pow_le le_rfl hq.le hc (he n) (hl q le_rfl n)

private theorem nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n <;> simp [pow_two]

theorem summable_durfeeSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2) / qPochhammer q n ^ 2 :=
  summable_qSeriesTerms hq 2 nat_le_sq

theorem summable_rogersRamanujanG {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2) / qPochhammer q n := by
  simpa only [pow_one] using summable_qSeriesTerms hq 1 nat_le_sq

theorem summable_rogersRamanujanH {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2 + n) / qPochhammer q n := by
  simpa only [pow_one] using summable_qSeriesTerms hq 1 (e
      := fun n => n ^ 2 + n) (fun _ => by omega)

theorem summable_durfeeSeries_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2) / qPochhammer q n ^ 2 :=
  summable_qSeriesTerms (by simpa [abs_of_pos hq0] using hq1) 2 nat_le_sq

theorem summable_rogersRamanujanG_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2) / qPochhammer q n := by
  simpa only [pow_one] using
    summable_qSeriesTerms (q := q) (by simpa [abs_of_pos hq0] using hq1) 1 nat_le_sq

theorem summable_rogersRamanujanH_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ => q ^ (n ^ 2 + n) / qPochhammer q n := by
  simpa only [pow_one] using summable_qSeriesTerms (q := q)
    (by simpa [abs_of_pos hq0] using hq1) 1 (e := fun n => n ^ 2 + n) (fun _ => by omega)

theorem durfeeSeries_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < durfeeSeries q :=
  (summable_durfeeSeries_real hq0 hq1).tsum_pos
    (fun n => div_nonneg (by positivity) (sq_nonneg _)) 0 (by simp)

theorem rogersRamanujanG_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < rogersRamanujanG q :=
  (summable_rogersRamanujanG_real hq0 hq1).tsum_pos
    (fun n => div_nonneg (by positivity) (qPochhammer_pos hq0 hq1 n).le) 0 (by simp)

theorem rogersRamanujanH_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < rogersRamanujanH q :=
  (summable_rogersRamanujanH_real hq0 hq1).tsum_pos
    (fun n => div_nonneg (by positivity) (qPochhammer_pos hq0 hq1 n).le) 0 (by simp)

end EulerianModularity
