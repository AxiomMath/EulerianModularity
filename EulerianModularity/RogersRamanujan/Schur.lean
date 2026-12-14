/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.GapPartitions

/-!
# Schur's finite recurrence

Gaussian polynomials `[L, k]_q = (q)_L / ((q)_k (q)_{L-k})` for `0 ≤ k ≤ L`, and `0` otherwise,
satisfy the two `q`-Pascal rules (6.2) and (6.3). Schur's formula [Lemma 6.1, (6.4)] expresses
`X_L^{(ε)}` as the alternating sum `∑_{j ∈ ℤ} (-1)^j q^{e_j} [L, k_j]_q` with
`e_j = j(5j + 1 + 2ε)/2` and `k_j = ⌊(L - 5j - ε)/2⌋`.

Throughout, `0 < q < 1` as in Section 6.1.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

/-- Schur's exponent `e_j = j(5j + 1 + 2ε)/2` (an integer). -/
@[expose] def schurExponent (ε : ℕ) (j : ℤ) : ℤ := j * (5 * j + 1 + 2 * ε) / 2

/-- Schur's lower index `k_j = ⌊(L - 5j - ε)/2⌋` (`Int` division by `2` rounds down). -/
@[expose] def schurIndex (ε L : ℕ) (j : ℤ) : ℤ := ((L : ℤ) - 5 * j - ε) / 2

theorem two_mul_schurExponent (ε : ℕ) (j : ℤ) :
    2 * schurExponent ε j = j * (5 * j + 1 + 2 * ε) := by
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have he : (5 * j + 1 + 2 * (ε : ℤ)) % 2 = (j + 1) % 2 := by omega
  have hm : (j * (5 * j + 1 + 2 * (ε : ℤ))) % 2 = 0 := by
    rw [Int.mul_emod, he]
    rcases hj with h | h
    · simp [h]
    · have : (j + 1) % 2 = 0 := by omega
      simp [this]
  unfold schurExponent
  omega

private theorem schurExponent_succ (ε : ℕ) (j : ℤ) :
    schurExponent ε (j + 1) = schurExponent ε j + (5 * j + ε + 3) := by
  have h := two_mul_schurExponent ε j
  have h' := two_mul_schurExponent ε (j + 1)
  nlinarith only [h, h']

private def schurTerm (q : ℝ) (ε L : ℕ) (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ j * q ^ schurExponent ε j * qBinomial q L (schurIndex ε L j)

-- At odd indices the residual is the negative of the next even residual.
private def schurEvenTerm (q : ℝ) (ε L : ℕ) (j : ℤ) : ℝ :=
  if ((L : ℤ) - 5 * j - ε) % 2 = 0 then
    (-1 : ℝ) ^ j * q ^ (schurExponent ε j + schurIndex ε L j) *
      qBinomial q (L - 2) (schurIndex ε L j)
  else 0

private theorem schurTerm_eq_zero_of_outside {q : ℝ} {ε L : ℕ} (hε : ε ≤ 1) {j : ℤ}
    (h : j ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : schurTerm q ε L j = 0 := by
  simp only [Finset.mem_Icc] at h
  rcases lt_or_ge j (-(L : ℤ)) with hj | hj
  · have hk : (L : ℤ) < schurIndex ε L j := by unfold schurIndex; omega
    simp [schurTerm, qBinomial_of_gt hk]
  · have hk : schurIndex ε L j < 0 := by unfold schurIndex; omega
    simp [schurTerm, qBinomial_of_neg hk]

private theorem summable_schurTerm {q : ℝ} {ε L : ℕ} (hε : ε ≤ 1) :
    Summable (schurTerm q ε L) :=
  (hasSum_sum_of_ne_finset_zero (fun _ hj => schurTerm_eq_zero_of_outside hε hj)).summable

private theorem summable_schurEvenTerm {q : ℝ} {ε L : ℕ} (hε : ε ≤ 1) :
    Summable (schurEvenTerm q ε L) := by
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) ?_).summable
  intro j hj
  simp only [Finset.mem_Icc] at hj
  by_cases h : ((L : ℤ) - 5 * j - ε) % 2 = 0
  · rw [schurEvenTerm, ite_eq_left h]
    rcases lt_or_ge j (-(L : ℤ)) with hj' | hj'
    · have hk : (↑(L - 2) : ℤ) < schurIndex ε L j := by unfold schurIndex; omega
      rw [qBinomial_of_gt hk, mul_zero]
    · have hk : schurIndex ε L j < 0 := by unfold schurIndex; omega
      rw [qBinomial_of_neg hk, mul_zero]
  · simp [schurEvenTerm, h]

private theorem schurTerm_residual {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ε : ℕ) {L : ℕ} (hL : 3 ≤ L) (j : ℤ) :
    schurTerm q ε L j - schurTerm q ε (L - 1) j - q ^ (L - 1) * schurTerm q ε (L - 2) j =
      schurEvenTerm q ε L j - schurEvenTerm q ε L (j + 1) := by
  let k := schurIndex ε L j
  have hk₂ : schurIndex ε (L - 2) j = k - 1 := by dsimp [k, schurIndex]; omega
  have hpred : (L - 1) - 1 = L - 2 := by omega
  have hcast : (↑(L - 1) : ℤ) = (L : ℤ) - 1 := by omega
  by_cases he : ((L : ℤ) - 5 * j - ε) % 2 = 0
  · have ho : ((L : ℤ) - 5 * (j + 1) - ε) % 2 ≠ 0 := by omega
    have hk₁ : schurIndex ε (L - 1) j = k - 1 := by dsimp [k, schurIndex]; omega
    rw [schurEvenTerm, ite_eq_left he, schurEvenTerm, ite_eq_right ho, sub_zero]
    simp only [schurTerm, ← show k = schurIndex ε L j from rfl, hk₁, hk₂]
    rw [qBinomial_pascal_left hq0 hq1 (by omega : 1 ≤ L) k]
    rw [qBinomial_pascal_right hq0 hq1 (by omega : 1 ≤ L - 1) k, hpred,
      zpow_add₀ hq0.ne', ← zpow_natCast q (L - 1), hcast]
    have hmul : q ^ k * q ^ ((L : ℤ) - 1 - k) = q ^ ((L : ℤ) - 1) := by
      rw [← zpow_add₀ hq0.ne']; congr 1; ring
    rw [← hmul]
    ring
  · have he' : ((L : ℤ) - 5 * (j + 1) - ε) % 2 = 0 := by omega
    have hk₁ : schurIndex ε (L - 1) j = k := by dsimp [k, schurIndex]; omega
    have hk' : schurIndex ε L (j + 1) = k - 2 := by dsimp [k, schurIndex]; omega
    rw [schurEvenTerm, ite_eq_right he, schurEvenTerm, ite_eq_left he', hk', zero_sub]
    simp only [schurTerm, ← show k = schurIndex ε L j from rfl, hk₁, hk₂]
    rw [qBinomial_pascal_right hq0 hq1 (by omega : 1 ≤ L) k]
    rw [qBinomial_pascal_left hq0 hq1 (by omega : 1 ≤ L - 1) (k - 1), hpred,
      show k - 1 - 1 = k - 2 by ring, ← zpow_natCast q (L - 1), hcast]
    have hmul : q ^ ((L : ℤ) - k) * q ^ (k - 1) = q ^ ((L : ℤ) - 1) := by
      rw [← zpow_add₀ hq0.ne']; congr 1; ring
    have hpow : schurExponent ε (j + 1) + (k - 2) = schurExponent ε j + ((L : ℤ) - k) := by
      rw [schurExponent_succ]
      dsimp [k, schurIndex]
      omega
    rw [← hmul, hpow, zpow_add₀ hq0.ne', zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_one]
    ring

private theorem hasSum_schur_initial {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ε L : ℕ} (hε : ε ≤ 1) (hL : 1 ≤ L) (hL' : L ≤ 2) :
    HasSum (schurTerm q ε L) (gapPolynomial ε q L) := by
  have hs := hasSum_single (f := schurTerm q ε L) 0 (by
    intro j hj
    rcases lt_or_ge j 0 with h | h
    · have hk : (L : ℤ) < schurIndex ε L j := by unfold schurIndex; omega
      simp [schurTerm, qBinomial_of_gt hk]
    · have hk : schurIndex ε L j < 0 := by unfold schurIndex; omega
      simp [schurTerm, qBinomial_of_neg hk])
  convert hs using 1
  rcases (show L = 1 ∨ L = 2 by omega) with rfl | rfl
  · have hk : schurIndex ε 1 0 = 0 := by unfold schurIndex; omega
    simp [schurTerm, schurExponent, gapPolynomial_one, hk, qBinomial_zero_right hq0 hq1]
  · rw [gapPolynomial_two hε]
    rcases (show ε = 0 ∨ ε = 1 by omega) with rfl | rfl
    · have hb := qBinomial_pascal_left hq0 hq1 (by omega : 1 ≤ 2) 1
      norm_num at hb
      have hb₁ : qBinomial q 1 1 = 1 := qBinomial_self hq0 hq1 1
      rw [hb₁, qBinomial_zero_right hq0 hq1, mul_one] at hb
      simpa [schurTerm, schurExponent, schurIndex] using hb.symm
    · norm_num [schurTerm, schurExponent, schurIndex, qBinomial_zero_right hq0 hq1]

/-- **Lemma 6.1** (Schur). For `L ≥ 1`,
`X_L = ∑_{j ∈ ℤ} (-1)^j q^{e_j} [L, k_j]_q` (a sum with finitely many nonzero terms). -/
theorem hasSum_schur {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ε : ℕ} (hε : ε ≤ 1) {L : ℕ}
    (hL : 1 ≤ L) :
    HasSum (fun j : ℤ => (-1 : ℝ) ^ j * q ^ schurExponent ε j * qBinomial q L (schurIndex ε L j))
      (gapPolynomial ε q L) := by
  change HasSum (schurTerm q ε L) _
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL' : L ≤ 2
    · exact hasSum_schur_initial hq0 hq1 hε hL hL'
    have hrec := gapPolynomial_rec_of_le ε q (L := L) (by omega) (by omega)
    have h₁ := ih (L - 1) (by omega) (by omega)
    have h₂ := (ih (L - 2) (by omega) (by omega)).mul_left (q ^ (L - 1))
    have he := (summable_schurEvenTerm (q := q) (L := L) hε).hasSum
    have he' := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr he
    have hz := (he.sub he').congr_fun
      (fun j => schurTerm_residual hq0 hq1 ε (L := L) (by omega) j)
    convert (hz.add h₂).add h₁ using 1
    · funext j
      ring
    · rw [sub_self, zero_add, add_comm, hrec]

end EulerianModularity
