/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.Schur
public import EulerianModularity.Durfee.MeanSquare
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The limiting series

Letting `L → ∞` in Schur's formula gives [(6.5), (6.6)]
`G(q) = P(q) ∑_{j ∈ ℤ} (-1)^j q^{j(5j+1)/2}` and `H(q) = P(q) ∑_{j ∈ ℤ} (-1)^j q^{j(5j+3)/2}`.
With `q = e^{-2πt}` and `Θ_s(t) = ∑_{j ∈ ℤ} (-1)^j e^{-πt(10j+s)²/20}` for `s ∈ {1, 3}`, this
is the factorization `F(it) = E(it) (Θ₁(t), Θ₃(t))` [(6.7)], and
`K_{5t}(1/2 + s/10, 0) = E(5it)² Θ_s(t)²` [(6.8)].

The Rogers–Ramanujan product identities (1.2), (1.3) follow, as in the second remark of
Section 6.2, from (6.5), (6.6) and Lemma 3.2 with `q` replaced by `q^5`; they are not used
elsewhere.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

private theorem tendsto_qBinomial_schurIndex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ε : ℕ) (j : ℤ) : Tendsto (fun L : ℕ => qBinomial q L (schurIndex ε L j)) atTop
      (𝓝 (durfeeSeries q)) := by
  let k := fun L => schurIndex ε L j
  have hk : Tendsto (fun L => (k L).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (2 * n + (5 * j + ε : ℤ).toNat)] with L hL
    dsimp [k, schurIndex]
    omega
  have hck : Tendsto (fun L => L - (k L).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (2 * n + (-(5 * j + ε : ℤ)).toNat)] with L hL
    dsimp [k, schurIndex]
    omega
  have h := tendsto_qPochhammer_durfeeSeries_inv hq0 hq1
  have hn := (durfeeSeries_pos hq0 hq1).ne'
  have hd := h.div ((h.comp hk).mul (h.comp hck)) (mul_ne_zero (inv_ne_zero hn) (inv_ne_zero hn))
  have he : (durfeeSeries q)⁻¹ / ((durfeeSeries q)⁻¹ * (durfeeSeries q)⁻¹) = durfeeSeries q := by
    field_simp
  rw [he] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop (Int.natAbs (5 * j + ε))] with L hL
  have hbox : 0 ≤ k L ∧ k L ≤ L := by dsimp [k, schurIndex]; omega
  rw [qBinomial, ite_eq_left hbox]
  rfl

private theorem natAbs_le_schurExponent {ε : ℕ} (hε : ε ≤ 1) (j : ℤ) :
    (j.natAbs : ℤ) ≤ schurExponent ε j := by
  have h := two_mul_schurExponent ε j
  have he : (ε : ℤ) ≤ 1 := by omega
  by_cases hj : 0 ≤ j
  · have he0 : (0 : ℤ) ≤ ε := by positivity
    have hj' : j = 0 ∨ 1 ≤ j := by omega
    have h' : 0 ≤ j * (5 * j - 1 + 2 * ε) := by
      rcases hj' with rfl | hp
      · simp
      · exact mul_nonneg hj (by omega)
    have hjabs : (j.natAbs : ℤ) = j := by omega
    rw [hjabs]
    nlinarith only [h, h']
  · have h' : 0 ≤ (-j) * (-5 * j - 3 - 2 * ε) := mul_nonneg (by omega) (by omega)
    have hjabs : (j.natAbs : ℤ) = -j := by omega
    rw [hjabs]
    nlinarith only [h, h']

private theorem tendsto_gapPolynomial_bilateral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ε : ℕ} (hε : ε ≤ 1) :
    Tendsto (gapPolynomial ε q) atTop
      (𝓝 (durfeeSeries q * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j)) := by
  have hP := durfeeSeries_pos hq0 hq1
  have hgeom : Summable (fun j : ℤ => q ^ j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hq0.le hq1,
      by simpa using summable_geometric_of_lt_one hq0.le hq1⟩
  rw [← tsum_mul_left]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun L j => (-1 : ℝ) ^ j * q ^ schurExponent ε j * qBinomial q L (schurIndex ε L j))
    (hgeom.mul_left (durfeeSeries q)) ?_ ?_).congr' ?_
  · intro j
    simpa [mul_comm] using (tendsto_qBinomial_schurIndex hq0 hq1 ε j).const_mul
      ((-1 : ℝ) ^ j * q ^ schurExponent ε j)
  · exact Eventually.of_forall fun L j => by
      have hB := qBinomial_nonneg hq0 hq1 L (schurIndex ε L j)
      have hB' : qBinomial q L (schurIndex ε L j) ≤ durfeeSeries q := by
        refine (qBinomial_le_inv_qPochhammer hq0 hq1 L _).trans ?_
        rw [inv_le_comm₀ (qPochhammer_pos hq0 hq1 _) hP]
        refine le_of_tendsto (tendsto_qPochhammer_durfeeSeries_inv hq0 hq1) ?_
        filter_upwards [eventually_ge_atTop (schurIndex ε L j).toNat] with n hn
        exact qPochhammer_antitone hq0 hq1 hn
      have hpow : q ^ schurExponent ε j ≤ q ^ j.natAbs := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (natAbs_le_schurExponent hε j)
      simp only [norm_mul, Real.norm_eq_abs, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_pos hq0, abs_of_nonneg hB]
      exact (mul_le_mul hpow hB' hB (pow_nonneg hq0.le _)).trans_eq (mul_comm ..)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact (hasSum_schur hq0 hq1 hε hL).tsum_eq

/-- **(6.5).** `G(q) = P(q) ∑_{j ∈ ℤ} (-1)^j q^{j(5j+1)/2}`. -/
theorem rogersRamanujanG_eq_bilateral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rogersRamanujanG q = durfeeSeries q * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ (j * (5 * j + 1) / 2) := by
  simpa [schurExponent] using tendsto_nhds_unique (tendsto_gapPolynomial_zero hq0 hq1)
    (tendsto_gapPolynomial_bilateral hq0 hq1 (ε := 0) (by decide))

/-- **(6.6).** `H(q) = P(q) ∑_{j ∈ ℤ} (-1)^j q^{j(5j+3)/2}`. -/
theorem rogersRamanujanH_eq_bilateral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rogersRamanujanH q = durfeeSeries q * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ (j * (5 * j + 3) / 2) := by
  simpa [schurExponent, show ∀ j : ℤ, 5 * j + 1 + 2 = 5 * j + 3 by intro j; omega] using
    tendsto_nhds_unique (tendsto_gapPolynomial_one hq0 hq1)
      (tendsto_gapPolynomial_bilateral hq0 hq1 (ε := 1) (by decide))

/-- `Θ_s(t) = ∑_{j ∈ ℤ} (-1)^j e^{-πt(10j+s)²/20}` [Section 6.2]. -/
@[expose] def rrTheta (s : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℤ, (-1 : ℝ) ^ j * Real.exp (-π * t * (10 * j + s) ^ 2 / 20)

private theorem exp_I_mul_q (t : ℝ) : cexp (2 * π * I * (I * t)) = ↑(Real.exp (-2 * π * t)) := by
  rw [Complex.ofReal_exp]
  push_cast
  congr 1
  linear_combination 2 * (π : ℂ) * (t : ℂ) * Complex.I_sq

private theorem rrTheta_eq_bilateral (ε : ℕ) (t : ℝ) :
    rrTheta (1 + 2 * ε) t = Real.exp (-π * t * (1 + 2 * (ε : ℝ)) ^ 2 / 20) *
      ∑' j : ℤ, (-1 : ℝ) ^ j * (Real.exp (-2 * π * t)) ^ schurExponent ε j := by
  rw [rrTheta, ← tsum_mul_left]
  congr 1
  funext j
  rw [← Real.rpow_intCast (Real.exp (-2 * π * t)) (schurExponent ε j), ← Real.exp_mul,
    mul_left_comm, ← Real.exp_add]
  congr 2
  have h : (2 : ℝ) * (schurExponent ε j : ℝ) = j * (5 * (j : ℝ) + 1 + 2 * ε) := by
    exact_mod_cast two_mul_schurExponent ε j
  push_cast
  linear_combination (π * t) * h

/-- **(6.7)**, first component: `g(it) = E(it) Θ₁(t)`. -/
theorem normalizedG_I_mul {t : ℝ} (ht : 0 < t) :
    normalizedG (I * t) = durfeeE (I * t) * rrTheta 1 t := by
  have hq := Real.exp_lt_one_iff.mpr (show -2 * π * t < 0 by nlinarith [Real.pi_pos])
  have h := rrTheta_eq_bilateral 0 t
  norm_num [schurExponent] at h
  rw [normalizedG, exp_I_mul_q, ← rogersRamanujanG_ofReal,
    rogersRamanujanG_eq_bilateral (Real.exp_pos _) hq, durfeeE_I_mul, h]
  push_cast
  rw [show cexp (↑π * ↑t / 12) * _ * (cexp _ * _) =
    (cexp (↑π * ↑t / 12) * cexp _) * (_ * _) from mul_mul_mul_comm .., ← Complex.exp_add]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- **(6.7)**, second component: `h(it) = E(it) Θ₃(t)`. -/
theorem normalizedH_I_mul {t : ℝ} (ht : 0 < t) :
    normalizedH (I * t) = durfeeE (I * t) * rrTheta 3 t := by
  have hq := Real.exp_lt_one_iff.mpr (show -2 * π * t < 0 by nlinarith [Real.pi_pos])
  have h := rrTheta_eq_bilateral 1 t
  norm_num [schurExponent, show ∀ j : ℤ, 5 * j + 1 + 2 = 5 * j + 3 by intro j; omega] at h
  rw [normalizedH, exp_I_mul_q, ← rogersRamanujanH_ofReal,
    rogersRamanujanH_eq_bilateral (Real.exp_pos _) hq, durfeeE_I_mul, h]
  push_cast
  rw [show cexp (↑π * ↑t / 12) * _ * (cexp _ * _) =
    (cexp (↑π * ↑t / 12) * cexp _) * (_ * _) from mul_mul_mul_comm .., ← Complex.exp_add]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- **(6.8).** `K_{5t}(1/2 + s/10, 0) = E(5it)² Θ_s(t)²` for `s ∈ {1, 3}`. -/
theorem kernelK_rrTheta {t : ℝ} (ht : 0 < t) {s : ℕ} (hs : s = 1 ∨ s = 3) :
    (kernelK (5 * t) (1 / 2 + s / 10) 0 : ℂ) = durfeeE (I * (5 * t)) ^ 2 * (rrTheta s t ^ 2 : ℝ)
        := by
  have ha : (1 / 2 + (s : ℝ) / 10) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> norm_num [Set.mem_Icc]
  rw [kernelK_eq (by positivity) ha (by norm_num [Set.mem_Icc])]
  have h : shiftedGaussianSum (5 * t) (1 / 2 + (s : ℝ) / 10) (cexp (2 * π * I * (0 : ℝ))) =
      (rrTheta s t : ℂ) := by
    rw [shiftedGaussianSum, rrTheta, Complex.ofReal_tsum]
    congr 1
    funext j
    simp only [ofReal_zero, mul_zero, exp_zero, one_zpow, mul_one]
    push_cast
    congr 1
    congr 1
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

private theorem schurExponent_rpow {q : ℝ} (hq : 0 < q) (ε : ℕ) (j : ℤ) :
    Real.sqrt (q ^ 5) ^ (j ^ 2) * (q ^ ((1 + 2 * (ε : ℝ)) / 2)) ^ j =
      q ^ schurExponent ε j := by
  have h : (2 : ℝ) * (schurExponent ε j : ℝ) = j * (5 * (j : ℝ) + 1 + 2 * ε) := by
    exact_mod_cast two_mul_schurExponent ε j
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q 5, ← Real.rpow_mul hq.le,
    ← Real.rpow_intCast, ← Real.rpow_intCast (q ^ _), ← Real.rpow_mul hq.le,
    ← Real.rpow_mul hq.le, ← Real.rpow_add hq, ← Real.rpow_intCast]
  congr 1
  push_cast
  linear_combination -h / 2

private theorem jacobiL_schur {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ε : ℕ) :
    jacobiL (q ^ 5) (↑(q ^ ((1 + 2 * (ε : ℝ)) / 2) : ℝ)) =
      (durfeeSeries (q ^ 5) : ℂ) * ↑(∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j) := by
  have hs := hasSum_jacobiL (q := q ^ 5) (by positivity)
    (pow_lt_one₀ hq0.le hq1 (by decide : 5 ≠ 0))
    (z := ↑(q ^ ((1 + 2 * (ε : ℝ)) / 2) : ℝ))
    (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq0 _).ne')
  rw [← hs.tsum_eq, Complex.ofReal_tsum, ← tsum_mul_left]
  congr 1
  funext j
  have hz := congrArg Complex.ofReal (schurExponent_rpow hq0 ε j)
  push_cast at hz
  push_cast
  -- Group the two powers carrying the quadratic and linear exponents.
  rw [mul_assoc ((-1 : ℂ) ^ j), hz]
  ring

private theorem prod_residues_five (q : ℝ) (ε n : ℕ) (hε : ε ≤ 1) :
    qPochhammer q (5 * n) = qPochhammer (q ^ 5) n *
      (∏ m ∈ Finset.range n, (1 - q ^ (5 * m + (3 + ε))) * (1 - q ^ (5 * m + (2 - ε)))) *
      (∏ m ∈ Finset.range n, (1 - q ^ (5 * m + (1 + ε))) * (1 - q ^ (5 * m + (4 - ε)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h0, qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, qPochhammer_succ,
      qPochhammer_succ, ih, qPochhammer_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      ← pow_mul]
    have hn : 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hn]
    interval_cases ε <;> norm_num <;> ring_nf

private theorem tendsto_prod_rr_residues {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ε : ℕ} (hε : ε ≤ 1) :
    Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      ((1 - q ^ (5 * m + (1 + ε))) * (1 - q ^ (5 * m + (4 - ε))))⁻¹) atTop
      (𝓝 (durfeeSeries q * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j)) := by
  let a : ℝ := 1 / 2 + (1 + 2 * (ε : ℝ)) / 10
  have h5 : Tendsto (fun n : ℕ => 5 * n) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hq5 : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hx : jacobiL (q ^ 5) (((q ^ 5) ^ (a - 1 / 2) : ℝ) : ℂ) =
      (durfeeSeries (q ^ 5) : ℂ) * ↑(∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j) := by
    have hz : (q ^ 5) ^ (a - 1 / 2) = q ^ ((1 + 2 * (ε : ℝ)) / 2) := by
      rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq0.le]
      congr 1
      push_cast
      dsimp [a]
      ring
    rw [hz, jacobiL_schur hq0 hq1]
  have hj := (Complex.continuous_re.tendsto _).comp
    (tendsto_prod_jacobiL (q := q ^ 5) (by positivity) hq5 a (Y := 1) one_ne_zero)
  have hcast : (jacobiL (q ^ 5) ↑((q ^ 5) ^ (a - 1 / 2))).re =
      durfeeSeries (q ^ 5) * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j := by
    rw [hx, ← Complex.ofReal_pow q 5, ← durfeeSeries_ofReal (q ^ 5), ← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [Function.comp_def, one_mul, inv_one, mul_one, hcast] at hj
  have hj' : Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      (1 - q ^ (5 * m + (3 + ε))) * (1 - q ^ (5 * m + (2 - ε)))) atTop
      (𝓝 (durfeeSeries (q ^ 5) * ∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j)) := by
    refine hj.congr fun n => ?_
    have hm (m : ℕ) : (q ^ 5) ^ ((m : ℝ) + a) = q ^ (5 * m + (3 + ε)) := by
      rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast]
      congr 1
      push_cast
      dsimp [a]
      ring
    have hm' (m : ℕ) : (q ^ 5) ^ ((m : ℝ) + 1 - a) = q ^ (5 * m + (2 - ε)) := by
      rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast]
      congr 1
      push_cast [show ε ≤ 2 by omega]
      dsimp [a]
      ring
    rw [← Complex.ofReal_re (∏ m ∈ Finset.range n, _)]
    congr 1
    push_cast
    exact Finset.prod_congr rfl fun m _ => by rw [hm, hm']; push_cast; rfl
  have h₁ := (tendsto_qPochhammer_durfeeSeries_inv (q := q ^ 5) (by positivity) hq5).mul hj'
  have h₂ := (tendsto_qPochhammer_durfeeSeries_inv hq0 hq1).comp h5
  have h := h₁.div h₂ (inv_ne_zero (durfeeSeries_pos hq0 hq1).ne')
  rw [inv_mul_cancel_left₀ (durfeeSeries_pos (by positivity : 0 < q ^ 5) hq5).ne', div_inv_eq_mul,
    mul_comm (∑' j : ℤ, (-1 : ℝ) ^ j * q ^ schurExponent ε j)] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_def]
  rw [Finset.prod_inv_distrib]
  apply (div_eq_iff (qPochhammer_pos hq0 hq1 _).ne').2
  have hp : 0 < ∏ m ∈ Finset.range n,
      (1 - q ^ (5 * m + (1 + ε))) * (1 - q ^ (5 * m + (4 - ε))) :=
    Finset.prod_pos fun m _ => mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
  rw [prod_residues_five q ε n hε, mul_comm (_⁻¹), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- The first Rogers–Ramanujan identity (1.2) for `0 < q < 1`:
`G(q) = ∏_{m ≥ 0} 1 / ((1 - q^{5m+1})(1 - q^{5m+4}))` [second remark of Section 6.2]. -/
theorem tendsto_prod_rogersRamanujanG {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n, ((1 - q ^ (5 * m + 1)) * (1 - q ^ (5 * m + 4)))⁻¹)
      atTop (𝓝 (rogersRamanujanG q)) := by
  rw [rogersRamanujanG_eq_bilateral hq0 hq1]
  simpa [schurExponent] using tendsto_prod_rr_residues hq0 hq1 (ε := 0) (by decide)

/-- The second Rogers–Ramanujan identity (1.3) for `0 < q < 1`:
`H(q) = ∏_{m ≥ 0} 1 / ((1 - q^{5m+2})(1 - q^{5m+3}))` [second remark of Section 6.2]. -/
theorem tendsto_prod_rogersRamanujanH {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n, ((1 - q ^ (5 * m + 2)) * (1 - q ^ (5 * m + 3)))⁻¹)
      atTop (𝓝 (rogersRamanujanH q)) := by
  rw [rogersRamanujanH_eq_bilateral hq0 hq1]
  simpa [schurExponent, show ∀ j : ℤ, 5 * j + 1 + 2 = 5 * j + 3 by intro j; omega] using
    tendsto_prod_rr_residues hq0 hq1 (ε := 1) (by decide)

end EulerianModularity
