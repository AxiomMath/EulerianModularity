/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.Gaussian
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Partitions with gaps at least two

A partition into distinct parts whose consecutive parts differ by at least two is a finite set
`S ⊆ ℕ` with no two consecutive elements. For `ε ∈ {0, 1}` and `L ≥ 1`, `X_L^{(ε)}` is the
generating polynomial of such partitions with all parts in `[1 + ε, L - 1]` [Section 6.1]. It
satisfies `X_L = X_{L-1} + q^{L-1} X_{L-2}` for `L ≥ 3` [(6.1)] with `X_1 = 1` and
`X_2 = 1 + (1 - ε) q`, and it increases to `G(q)` for `ε = 0` and to `H(q)` for `ε = 1`
[Section 2.2, Section 6.1].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Filter Topology

/-- The gap partitions with parts in `[1 + ε, L - 1]`: subsets with no two consecutive
elements. -/
@[expose] def gapPartitions (ε L : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc (1 + ε) (L - 1)).powerset.filter fun S => ∀ x ∈ S, x + 1 ∉ S

/-- `X_L^{(ε)}(q) = ∑ q^{|λ|}` over partitions `λ` with gaps at least two and parts in
`[1 + ε, L - 1]` [Section 6.1]. -/
@[expose] def gapPolynomial (ε : ℕ) (q : ℝ) (L : ℕ) : ℝ :=
  ∑ S ∈ gapPartitions ε L, q ^ (∑ x ∈ S, x)

private theorem mem_gapPartitions {ε L : ℕ} {S : Finset ℕ} :
    S ∈ gapPartitions ε L ↔ (∀ x ∈ S, 1 + ε ≤ x ∧ x ≤ L - 1) ∧
      (∀ x ∈ S, x + 1 ∉ S) := by
  simp only [gapPartitions, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Icc]

private theorem gapPartitions_eq_singleton_empty {ε L : ℕ} (h : L - 1 < 1 + ε) :
    gapPartitions ε L = {∅} := by
  ext S
  simp only [mem_gapPartitions, Finset.mem_singleton]
  constructor
  · intro hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have := hs.1 x hx
    omega
  · rintro rfl
    simp

private theorem gapPolynomial_eq_one {ε L : ℕ} (h : L - 1 < 1 + ε) (q : ℝ) :
    gapPolynomial ε q L = 1 := by
  simp [gapPolynomial, gapPartitions_eq_singleton_empty h]

theorem gapPolynomial_one (ε : ℕ) (q : ℝ) : gapPolynomial ε q 1 = 1 :=
  gapPolynomial_eq_one (by omega) q

theorem gapPolynomial_two {ε : ℕ} (hε : ε ≤ 1) (q : ℝ) :
    gapPolynomial ε q 2 = 1 + (1 - ε) * q := by
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
  · have h : gapPartitions 0 2 = insert ∅ {{1}} := by decide
    simp [gapPolynomial, h]
  · rw [gapPolynomial_eq_one (by omega)]
    norm_num

/-- The recurrence (6.1) whenever the top part is allowed. -/
theorem gapPolynomial_rec_of_le (ε : ℕ) (q : ℝ) {L : ℕ} (hL : 3 ≤ L)
    (ha : 1 + ε ≤ L - 1) :
    gapPolynomial ε q L = gapPolynomial ε q (L - 1) + q ^ (L - 1) * gapPolynomial ε q (L - 2) := by
  classical
  let a := L - 1
  let w := fun S : Finset ℕ => q ^ (∑ x ∈ S, x)
  have hsmall : (gapPartitions ε L).filter (fun S => a ∉ S) = gapPartitions ε (L - 1) := by
      ext S
      simp only [Finset.mem_filter, mem_gapPartitions]
      constructor
      · rintro ⟨⟨hb, hg⟩, hn⟩
        refine ⟨fun x hx => ⟨(hb x hx).1, ?_⟩, hg⟩
        have hup := (hb x hx).2
        have hne : x ≠ a := fun e => hn (e ▸ hx)
        dsimp [a] at hne
        omega
      · rintro ⟨hb, hg⟩
        refine ⟨⟨fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩, hg⟩, ?_⟩
        intro h
        have := (hb a h).2
        dsimp [a] at *
        omega
  have hlarge : (∑ S ∈ (gapPartitions ε L).filter (fun S => a ∈ S), w S) =
        ∑ S ∈ gapPartitions ε (L - 2), q ^ a * w S := by
      symm
      refine Finset.sum_bij (fun S _ => insert a S) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hb, hg⟩ := mem_gapPartitions.mp hS
        refine Finset.mem_filter.mpr ⟨mem_gapPartitions.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨ha, le_rfl⟩
          · exact ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩
        · intro x hx hy
          rcases Finset.mem_insert.mp hx with hx | hx <;>
            rcases Finset.mem_insert.mp hy with hy | hy
          · omega
          · have := (hb (x + 1) hy).2
            dsimp [a] at *
            omega
          · have := (hb x hx).2
            dsimp [a] at *
            omega
          · exact hg x hx hy
      · intro S hS T hT h
        have hn (U : Finset ℕ) (hU : U ∈ gapPartitions ε (L - 2)) : a ∉ U := by
          intro hm
          have := ((mem_gapPartitions.mp hU).1 a hm).2
          dsimp [a] at *
          omega
        simpa [Finset.erase_insert (hn S hS), Finset.erase_insert (hn T hT)] using
          congrArg (fun U => U.erase a) h
      · intro S hS
        obtain ⟨hS, hmem⟩ := Finset.mem_filter.mp hS
        obtain ⟨hb, hg⟩ := mem_gapPartitions.mp hS
        refine ⟨S.erase a, mem_gapPartitions.mpr ⟨?_, ?_⟩, Finset.insert_erase hmem⟩
        · intro x hx
          obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
          refine ⟨(hb x hx).1, ?_⟩
          have hnx : x + 1 ≠ a := fun e => hg x hx (e ▸ hmem)
          have := (hb x hx).2
          dsimp [a] at *
          omega
        · intro x hx hy
          exact hg x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      · intro S hS
        have hn : a ∉ S := by
          intro hm
          have := ((mem_gapPartitions.mp hS).1 a hm).2
          dsimp [a] at *
          omega
        simp [w, Finset.sum_insert hn, pow_add]
  change (∑ S ∈ gapPartitions ε L, w S) = _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun S => a ∈ S), hlarge, hsmall,
    ← Finset.mul_sum, add_comm]
  rfl

/-- The recurrence (6.1), for `ε ∈ {0, 1}` and `L ≥ 3`. -/
theorem gapPolynomial_rec {ε : ℕ} (hε : ε ≤ 1) (q : ℝ) {L : ℕ} (hL : 3 ≤ L) :
    gapPolynomial ε q L = gapPolynomial ε q (L - 1) + q ^ (L - 1) * gapPolynomial ε q (L - 2) :=
  gapPolynomial_rec_of_le ε q hL (by omega)

private def gapTerm (ε : ℕ) (q : ℝ) (L n : ℕ) : ℝ :=
  q ^ (n ^ 2 + ε * n) * qBinomial q (L - ε - n) n

private theorem gapTerm_vanishes (ε : ℕ) (q : ℝ) {L n : ℕ} (hn : 0 < n)
    (h : L < ε + 2 * n) : gapTerm ε q L n = 0 := by
  unfold gapTerm
  rw [qBinomial_of_gt (by omega), mul_zero]

private theorem gapTerm_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ε L : ℕ) :
    gapTerm ε q L 0 = 1 := by
  simp [gapTerm, qBinomial_zero_right hq0 hq1]

private theorem gapTerm_summable (ε : ℕ) (q : ℝ) (L : ℕ) : Summable (gapTerm ε q L) :=
  (hasSum_sum_of_ne_finset_zero (s := Finset.range (L + 1)) fun n hn =>
    gapTerm_vanishes ε q (by simpa using Nat.pos_of_ne_zero (by
      intro he; subst n; exact hn (by simp))) (by
      rw [Finset.mem_range] at hn
      omega)).summable

private theorem gapTerm_succ_rec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ε L : ℕ}
    (hε : ε ≤ 1) (hL : 3 ≤ L) (n : ℕ) :
    gapTerm ε q L (n + 1) = gapTerm ε q (L - 1) (n + 1) +
      q ^ (L - 1) * gapTerm ε q (L - 2) n := by
  by_cases hn : ε + (n + 1) < L
  · have h := qBinomial_pascal_right hq0 hq1 (L := L - ε - (n + 1)) (by omega)
        (↑(n + 1) : ℤ)
    rw [show L - ε - (n + 1) - 1 = L - 1 - ε - (n + 1) by omega,
      show L - 1 - ε - (n + 1) = L - 2 - ε - n by omega,
      show (↑(n + 1) : ℤ) - 1 = (n : ℤ) by omega] at h
    unfold gapTerm
    rw [h, mul_add, show L - 1 - ε - (n + 1) = L - 2 - ε - n by omega]
    congr 1
    by_cases hz : L < ε + 2 * (n + 1)
    · rw [qBinomial_of_gt (L := L - 2 - ε - n) (k := n) (by omega)]
      ring
    · rw [show (↑(L - ε - (n + 1)) : ℤ) - ↑(n + 1) =
          (↑(L - ε - 2 * (n + 1)) : ℤ) by omega, zpow_natCast]
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      apply congrArg (fun e : ℕ => q ^ e * qBinomial q (L - 2 - ε - n) n)
      have hsum : L - ε - 2 * (n + 1) + (ε + 2 * (n + 1)) = L := by omega
      have h₁ : (n + 1)^2 + ε * (n + 1) + (L - ε - 2 * (n + 1)) + 1 =
          n^2 + ε * n + (L - ε - 2 * (n + 1) + (ε + 2 * (n + 1))) := by ring
      rw [hsum] at h₁
      omega
  · rw [gapTerm_vanishes ε q (by omega) (by omega),
      gapTerm_vanishes ε q (by omega) (by omega),
      gapTerm_vanishes ε q (by omega) (by omega)]
    ring

/-- The finite counterpart of the staircase expansion of Section 2.2. Its two sides
obey the same largest-part recurrence, by the second `q`-Pascal rule. -/
private theorem gapPolynomial_eq_tsum_gapTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ε L : ℕ} (hε : ε ≤ 1) (hL : 1 ≤ L) :
    gapPolynomial ε q L = ∑' n : ℕ, gapTerm ε q L n := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    rcases (show L = 1 ∨ L = 2 ∨ 3 ≤ L by omega) with rfl | rfl | hL'
    · rw [gapPolynomial_one, tsum_eq_single 0 (fun n hn =>
          gapTerm_vanishes ε q (Nat.pos_of_ne_zero hn) (by omega)), gapTerm_zero hq0 hq1]
    · rw [gapPolynomial_two hε, tsum_eq_sum (s := Finset.range 2) (fun n hn =>
          gapTerm_vanishes ε q (by rw [Finset.mem_range] at hn; omega) (by
            rw [Finset.mem_range] at hn; omega)), Finset.sum_range_succ, Finset.sum_range_one,
          gapTerm_zero hq0 hq1]
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · have hqB : qBinomial q 1 1 = 1 := qBinomial_self hq0 hq1 1
        norm_num [gapTerm, hqB]
      · rw [gapTerm_vanishes 1 q (by decide) (by decide)]
        norm_num
    · have hs (N : ℕ) : Summable (fun n => gapTerm ε q N (n + 1)) :=
        (summable_nat_add_iff 1).2 (gapTerm_summable ε q N)
      rw [gapPolynomial_rec_of_le ε q hL' (by omega), ih (L - 1) (by omega) (by omega),
        ih (L - 2) (by omega) (by omega), (gapTerm_summable ε q L).tsum_eq_zero_add,
        (gapTerm_summable ε q (L - 1)).tsum_eq_zero_add, gapTerm_zero hq0 hq1,
        gapTerm_zero hq0 hq1]
      simp_rw [gapTerm_succ_rec hq0 hq1 hε hL',
        (hs (L - 1)).tsum_add ((gapTerm_summable ε q (L - 2)).mul_left _), tsum_mul_left]
      ring

private theorem tendsto_gapPolynomial {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ε : ℕ}
    (hε : ε ≤ 1) (hS : Summable (fun n : ℕ => q ^ (n ^ 2 + ε * n) / qPochhammer q n)) :
    Tendsto (gapPolynomial ε q) atTop (𝓝 (∑' n : ℕ, q ^ (n ^ 2 + ε * n) / qPochhammer q n)) := by
  refine (tendsto_tsum_of_dominated_convergence (f := gapTerm ε q) hS ?_ ?_).congr' ?_
  · intro n
    have hsub : Tendsto (fun L : ℕ => L - ε - n) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [eventually_ge_atTop (b + ε + n)] with L hL
      omega
    simpa [gapTerm, div_eq_mul_inv] using
      (tendsto_qBinomial_fixed hq0 hq1 n |>.comp hsub).const_mul (q ^ (n ^ 2 + ε * n))
  · exact Eventually.of_forall fun L n => by
      rw [gapTerm, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg hq0.le _) (qBinomial_nonneg hq0 hq1 _ _)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (qBinomial_le_inv_qPochhammer hq0 hq1 _ (n : ℤ))
        (pow_nonneg hq0.le _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact (gapPolynomial_eq_tsum_gapTerm hq0 hq1 hε hL).symm

/-- `X_L^{(0)} → G(q)` [Section 2.2, Section 6.1]. -/
theorem tendsto_gapPolynomial_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (gapPolynomial 0 q) atTop (𝓝 (rogersRamanujanG q)) := by
  simpa [rogersRamanujanG] using tendsto_gapPolynomial hq0 hq1 (ε := 0) (by decide)
    (by simpa using summable_rogersRamanujanG_real hq0 hq1)

/-- `X_L^{(1)} → H(q)` [Section 2.2, Section 6.1]. -/
theorem tendsto_gapPolynomial_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (gapPolynomial 1 q) atTop (𝓝 (rogersRamanujanH q)) := by
  simpa [rogersRamanujanH] using tendsto_gapPolynomial hq0 hq1 (ε := 1) (by decide)
    (by simpa using summable_rogersRamanujanH_real hq0 hq1)

end EulerianModularity
