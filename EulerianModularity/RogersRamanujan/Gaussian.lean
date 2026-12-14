/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Rectangle

/-! # Gaussian polynomials and the `q`-Pascal rules -/

public noncomputable section

namespace EulerianModularity

/-- The Gaussian polynomial `[L, k]_q`, with `[L, k]_q = 0` for `k < 0` or `k > L`. -/
@[expose] def qBinomial (q : ℝ) (L : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k ≤ L then
    qPochhammer q L / (qPochhammer q k.toNat * qPochhammer q (L - k.toNat))
  else 0

theorem qBinomial_of_neg {q : ℝ} {L : ℕ} {k : ℤ} (hk : k < 0) : qBinomial q L k = 0 := by
  simp [qBinomial, hk.not_ge]

theorem qBinomial_of_gt {q : ℝ} {L : ℕ} {k : ℤ} (hk : (L : ℤ) < k) : qBinomial q L k = 0 := by
  simp [qBinomial, hk.not_ge]

theorem qBinomial_zero_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) :
    qBinomial q L 0 = 1 := by
  simp [qBinomial, (qPochhammer_pos hq0 hq1 L).ne']

theorem qBinomial_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) :
    qBinomial q L L = 1 := by
  simp [qBinomial, (qPochhammer_pos hq0 hq1 L).ne']

theorem qBinomial_symm (q : ℝ) (L : ℕ) (k : ℤ) :
    qBinomial q L ((L : ℤ) - k) = qBinomial q L k := by
  by_cases hk : 0 ≤ k ∧ k ≤ L
  · have h' : 0 ≤ (L : ℤ) - k ∧ (L : ℤ) - k ≤ L := by omega
    rw [qBinomial, ite_eq_left h', qBinomial, ite_eq_left hk]
    have ha : ((L : ℤ) - k).toNat = L - k.toNat := by omega
    have hb : L - (L - k.toNat) = k.toNat := by omega
    rw [ha, hb, mul_comm]
  · have h' : ¬(0 ≤ (L : ℤ) - k ∧ (L : ℤ) - k ≤ L) := by omega
    rw [qBinomial, ite_eq_right h', qBinomial, ite_eq_right hk]

/-- The first `q`-Pascal rule (6.2): `[L, k] = [L-1, k-1] + q^k [L-1, k]`. -/
theorem qBinomial_pascal_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {L : ℕ} (hL : 1 ≤ L) (k : ℤ) :
    qBinomial q L k = qBinomial q (L - 1) (k - 1) + q ^ k * qBinomial q (L - 1) k := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · simp [qBinomial_of_neg hneg, qBinomial_of_neg (k := k - 1) (by omega)]
  · simp [qBinomial_zero_right hq0 hq1, qBinomial_of_neg (k := -1) (by norm_num)]
  rcases lt_trichotomy k (L : ℤ) with hlt | rfl | hgt
  · have hk₁ : 0 ≤ k - 1 ∧ k - 1 ≤ (↑(L - 1) : ℤ) := by omega
    have hk₂ : 0 ≤ k ∧ k ≤ (↑(L - 1) : ℤ) := by omega
    rw [qBinomial, ite_eq_left ⟨hpos.le, hlt.le⟩, qBinomial, ite_eq_left hk₁, qBinomial,
        ite_eq_left hk₂]
    let a := (k - 1).toNat
    let b := L - 1 - k.toNat
    have ha : k.toNat = a + 1 := by dsimp [a]; omega
    have hza : k = (↑(a + 1) : ℤ) := by omega
    have hb : L - k.toNat = b + 1 := by dsimp [b]; omega
    have hb' : L - 1 - (k - 1).toNat = b + 1 := by dsimp [b]; omega
    conv_lhs => rw [show L = (L - 1) + 1 by omega, qPochhammer_succ]
    simp only [Nat.sub_add_cancel hL]
    rw [hb', hb, ha, hza, zpow_natCast, qPochhammer_succ q a, qPochhammer_succ q b]
    have hab : a + 1 + (b + 1) = L := by omega
    have hprod : q ^ L = q ^ (a + 1) * q ^ (b + 1) := by rw [← pow_add, hab]
    have hqa := (qPochhammer_pos hq0 hq1 a).ne'
    have hqb := (qPochhammer_pos hq0 hq1 b).ne'
    have hfa : 1 - q ^ (a + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    have hfb : 1 - q ^ (b + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    rw [hprod]
    rw [show ((↑(a + 1) : ℤ) - 1).toNat = a by omega,
      show L - 1 - (a + 1) = b by omega]
    field_simp
    ring
  · have hcast : (L : ℤ) - 1 = (↑(L - 1) : ℤ) := by omega
    rw [hcast, qBinomial_self hq0 hq1, qBinomial_self hq0 hq1, qBinomial_of_gt (by omega)]
    ring
  · rw [qBinomial_of_gt hgt, qBinomial_of_gt (by omega), qBinomial_of_gt (by omega)]
    ring

/-- The second `q`-Pascal rule (6.3): `[L, k] = [L-1, k] + q^{L-k} [L-1, k-1]`. -/
theorem qBinomial_pascal_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {L : ℕ} (hL : 1 ≤ L) (k : ℤ) :
    qBinomial q L k = qBinomial q (L - 1) k + q ^ ((L : ℤ) - k) * qBinomial q (L - 1) (k - 1) := by
  have h := qBinomial_pascal_left hq0 hq1 hL ((L : ℤ) - k)
  rw [qBinomial_symm, show (L : ℤ) - k - 1 = (↑(L - 1) : ℤ) - k by omega,
    qBinomial_symm, show (L : ℤ) - k = (↑(L - 1) : ℤ) - (k - 1) by omega,
    qBinomial_symm] at h
  rwa [show (↑(L - 1) : ℤ) - (k - 1) = (L : ℤ) - k by omega] at h

open Filter Topology

theorem qBinomial_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (k : ℤ) :
    0 ≤ qBinomial q L k := by
  unfold qBinomial
  split
  · exact div_nonneg (qPochhammer_pos hq0 hq1 _).le
      (mul_nonneg (qPochhammer_pos hq0 hq1 _).le (qPochhammer_pos hq0 hq1 _).le)
  · rfl

theorem qBinomial_le_inv_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (k : ℤ) :
    qBinomial q L k ≤ (qPochhammer q k.toNat)⁻¹ := by
  unfold qBinomial
  split
  · rw [div_mul_eq_div_div_swap, inv_eq_one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (qPochhammer_pos hq0 hq1 _)).2
      (qPochhammer_antitone hq0 hq1 (Nat.sub_le ..))) (qPochhammer_pos hq0 hq1 _).le
  · exact inv_nonneg.mpr (qPochhammer_pos hq0 hq1 _).le

theorem tendsto_qBinomial_fixed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Tendsto (fun L : ℕ => qBinomial q L k) atTop (𝓝 (qPochhammer q k)⁻¹) := by
  have h := tendsto_qPochhammer_durfeeSeries_inv hq0 hq1
  have hP := (durfeeSeries_pos hq0 hq1).ne'
  have hn : qPochhammer q k * (durfeeSeries q)⁻¹ ≠ 0 :=
    mul_ne_zero (qPochhammer_pos hq0 hq1 k).ne' (inv_ne_zero hP)
  have hsub : Tendsto (fun n : ℕ => n - k) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + k)] with n hn
    omega
  have hd := h.div (tendsto_const_nhds.mul (h.comp hsub)) hn
  have he : (durfeeSeries q)⁻¹ / (qPochhammer q k * (durfeeSeries q)⁻¹) = (qPochhammer q k)⁻¹ := by
    field_simp [(qPochhammer_pos hq0 hq1 k).ne']
  rw [he] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop k] with L hL
  simp [qBinomial, hL]

end EulerianModularity
