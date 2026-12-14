/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Pochhammer
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Durfee rectangles

The rectangle identity `∑_{n ≥ 0} q^{n(n+k)} / ((q)_n (q)_{n+k}) = P(q)` for `0 < q < 1` and
every `k ≥ 0` [Lemma 3.1, (3.1)], proved by the recurrence
`u_{n,k+1} = q^n u_{n,k} + (1 - q^{n+1}) u_{n+1,k}` [(3.2)]. Letting `k → ∞` gives the product
formula `P(q) = 1 / (q)_∞` [(1.4), and the remark after (6.6)].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Filter Topology

private abbrev rectTerm {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜) (n k : ℕ) : 𝕜 :=
  q ^ (n * (n + k)) / (qPochhammer q n * qPochhammer q (n + k))

private theorem rectTerm_succ {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ) :
    rectTerm q n (k + 1) =
      q ^ n * rectTerm q n k + (1 - q ^ (n + 1)) * rectTerm q (n + 1) k := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_norm_qPochhammer_rclike 𝕜 hq
  have hne (i : ℕ) : qPochhammer q i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc.trans_le (hl q le_rfl i)).ne')
  have h₁ : n * (n + (k + 1)) = n + n * (n + k) := by ring
  have h₂ : (n + 1) * (n + 1 + k) = n + n * (n + k) + (n + k + 1) := by ring
  simp only [rectTerm]
  rw [h₁, h₂, show n + (k + 1) = n + k + 1 by omega,
    show n + 1 + k = n + k + 1 by omega, pow_add q _ (n + k + 1), pow_add q n]
  -- Clear the unshifted factors and expand each of the two shifted factors once.
  have hn : 1 - q ^ (n + 1) ≠ 0 := by
    have h := hne (n + 1)
    rw [qPochhammer_succ] at h
    exact right_ne_zero_of_mul h
  have hnk : 1 - q ^ (n + k + 1) ≠ 0 := by
    have h := hne (n + k + 1)
    rw [qPochhammer_succ] at h
    exact right_ne_zero_of_mul h
  simp only [qPochhammer_succ q n, qPochhammer_succ q (n + k)]
  field_simp [hne, hn, hnk]
  ring

private theorem norm_rectTerm_le {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {c : ℝ} (hc : 0 < c) (hl : ∀ i, c ≤ ‖qPochhammer q i‖) (n k : ℕ) :
    ‖rectTerm q n k‖ ≤ (c ^ 2)⁻¹ * ‖q‖ ^ n := by
  simp only [rectTerm, norm_div, norm_pow, norm_mul]
  rw [div_eq_mul_inv, mul_comm ((c ^ 2)⁻¹)]
  refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hq.le ?_) (inv_anti₀ (pow_pos hc 2) ?_)
    (by positivity) (by positivity)
  · cases n <;> simp
    omega
  · rw [pow_two]
    exact mul_le_mul (hl n) (hl (n + k)) hc.le (norm_nonneg _)

private theorem hasSum_rectTerm {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n => rectTerm q n k) (durfeeSeries q) := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_norm_qPochhammer_rclike 𝕜 hq
  have hs : Summable (fun n : ℕ => (c ^ 2)⁻¹ * ‖q‖ ^ n) :=
    (summable_geometric_of_norm_lt_one (x := ‖q‖) (by simpa using hq)).mul_left _
  induction k with
  | zero =>
    have hu := hs.of_norm_bounded (fun n => norm_rectTerm_le hq hc (hl q le_rfl) n 0)
    simpa only [rectTerm, Nat.add_zero, ← pow_two, durfeeSeries] using hu.hasSum
  | succ k ih =>
    have ha : Summable (fun n => q ^ n * rectTerm q n k) := hs.of_norm_bounded fun n => by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans
        (norm_rectTerm_le hq hc (hl q le_rfl) n k)
    let a := ∑' n, q ^ n * rectTerm q n k
    have hb : HasSum (fun n => (1 - q ^ n) * rectTerm q n k) (durfeeSeries q - a) := by
      convert ih.sub ha.hasSum using 1
      funext n
      simp only [sub_mul, one_mul]
    have hb₀ : (1 - q ^ (0 : ℕ)) * rectTerm q 0 k = 0 := by simp
    have hshift : HasSum (fun n => (1 - q ^ (n + 1)) * rectTerm q (n + 1) k)
        (durfeeSeries q - a) := by
      apply (hasSum_nat_add_iff (f := fun n => (1 - q ^ n) * rectTerm q n k) 1).mpr
      simpa only [Finset.sum_range_one, hb₀, add_zero] using hb
    have hreindex : (fun n => q ^ n * rectTerm q n k + (1 - q ^ (n + 1)) * rectTerm q (n + 1) k) =
        (fun n => rectTerm q n (k + 1)) := funext fun n => (rectTerm_succ hq n k).symm
    have ha' : HasSum (fun n => q ^ n * rectTerm q n k) a := ha.hasSum
    have hab : a + (durfeeSeries q - a) = durfeeSeries q := by abel
    simpa only [hreindex, hab] using ha'.add hshift

/-- The summand `u_{n,k} = q^{n(n+k)} / ((q)_n (q)_{n+k})` of the rectangle identity. -/
@[expose] def rectangleTerm (q : ℝ) (n k : ℕ) : ℝ :=
  q ^ (n * (n + k)) / (qPochhammer q n * qPochhammer q (n + k))

/-- The recurrence `u_{n,k+1} = q^n u_{n,k} + (1 - q^{n+1}) u_{n+1,k}` [(3.2)]. -/
theorem rectangleTerm_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    rectangleTerm q n (k + 1) =
      q ^ n * rectangleTerm q n k + (1 - q ^ (n + 1)) * rectangleTerm q (n + 1) k := by
  exact rectTerm_succ (by simpa [abs_of_pos hq0] using hq1) n k

/-- **Lemma 3.1** (Durfee rectangles). For `0 < q < 1` and `k ≥ 0`,
`∑_{n ≥ 0} q^{n(n+k)} / ((q)_n (q)_{n+k}) = P(q)`. -/
theorem hasSum_rectangleTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    HasSum (fun n => rectangleTerm q n k) (durfeeSeries q) := by
  exact hasSum_rectTerm (by simpa [abs_of_pos hq0] using hq1) k

/-- In the rectangle limit, the column of index zero is the only surviving summand. -/
theorem durfeeSeries_eq_inv_of_tendsto_qPochhammer {𝕜 : Type*} [RCLike 𝕜] {q p : 𝕜}
    (hq : ‖q‖ < 1) (hp : p ≠ 0) (ht : Tendsto (qPochhammer q) atTop (𝓝 p)) :
    durfeeSeries q = p⁻¹ := by
  obtain ⟨c, hc, hl⟩ := exists_pos_le_norm_qPochhammer_rclike 𝕜 hq
  have hs : Summable (fun n : ℕ => (c ^ 2)⁻¹ * ‖q‖ ^ n) :=
    (summable_geometric_of_norm_lt_one (x := ‖q‖) (by simpa using hq)).mul_left _
  let g : ℕ → 𝕜 := fun n => if n = 0 then p⁻¹ else 0
  have hpoint (n : ℕ) : Tendsto (fun k => rectTerm q n k) atTop (𝓝 (g n)) := by
    cases n with
    | zero => simpa [rectTerm, g, one_div] using ht.inv₀ hp
    | succ n =>
      have hn : qPochhammer q (n + 1) ≠ 0 :=
        norm_ne_zero_iff.mp ((hc.trans_le (hl q le_rfl _)).ne')
      have hshift : Tendsto (fun k : ℕ => n + 1 + k) atTop atTop := by
        simpa only [Nat.add_comm] using tendsto_add_atTop_nat (n + 1)
      have hden : Tendsto (fun k => qPochhammer q (n + 1 + k)) atTop (𝓝 p) := ht.comp hshift
      have hm : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
      have hnum : Tendsto (fun k => (q ^ (n + 1)) ^ (n + 1 + k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm).comp hshift
      have hnum' : Tendsto (fun k => q ^ ((n + 1) * (n + 1 + k))) atTop (𝓝 0) := by
        simpa only [pow_mul] using hnum
      have hdiv : Tendsto (fun k => rectTerm q (n + 1) k) atTop
          (𝓝 (0 / (qPochhammer q (n + 1) * p))) :=
        hnum'.div (tendsto_const_nhds.mul hden) (mul_ne_zero hn hp)
      simpa only [g, Nat.succ_ne_zero, ite_false, zero_div] using hdiv
  have hlim := tendsto_tsum_of_dominated_convergence hs hpoint
    (Eventually.of_forall fun k n => norm_rectTerm_le hq hc (hl q le_rfl) n k)
  have hsum : (∑' n, g n) = p⁻¹ := by
    rw [tsum_eq_single 0 (fun n hn => ite_eq_right hn)]
    simp
  simp only [hsum, (hasSum_rectTerm hq _).tsum_eq] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- The product formula `(q)_n → 1 / P(q)`, that is, `P(q) = ∏_{j ≥ 1} (1 - q^j)^{-1}`
[(1.4)], obtained from Lemma 3.1 by letting `k → ∞`. -/
theorem tendsto_qPochhammer_durfeeSeries_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (qPochhammer q) atTop (𝓝 (durfeeSeries q)⁻¹) := by
  have hq : ‖q‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  obtain ⟨p, hp, ht⟩ := exists_ne_zero_tendsto_qPochhammer hq
  simpa only [durfeeSeries_eq_inv_of_tendsto_qPochhammer hq hp ht, inv_inv] using ht

theorem durfeeSeries_inv_le_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (durfeeSeries q)⁻¹ ≤ qPochhammer q n := by
  apply le_of_tendsto (tendsto_qPochhammer_durfeeSeries_inv hq0 hq1)
  exact (eventually_ge_atTop n).mono fun _ hm => qPochhammer_antitone hq0 hq1 hm

end EulerianModularity
