/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Holomorphic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Durfee square series counts partitions

For a cutoff on the largest part, independent multiplicities of the allowed parts give the
reciprocal finite `q`-Pochhammer product. Exhausting the partitions by these cutoffs and using
the product formula gives the partition generating function [(1.4), Section 2.1].
-/

public noncomputable section

namespace EulerianModularity

open Filter Topology

@[expose] def multiplicityParts {k : ℕ} (a : Fin k → ℕ) : Multiset ℕ :=
  ∑ i, a i • ({i.val + 1} : Multiset ℕ)

theorem size_of_mem_multiplicityParts {k : ℕ} {a : Fin k → ℕ} {j : ℕ}
    (hj : j ∈ multiplicityParts a) : 0 < j ∧ j ≤ k := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hj
  rw [Multiset.nsmul_singleton] at hi
  have hji := (Multiset.mem_replicate.mp hi).2
  subst j
  exact ⟨Nat.succ_pos _, i.isLt⟩

theorem count_multiplicityParts {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (multiplicityParts a).count (i.val + 1) = a i := by
  change Multiset.countAddMonoidHom (i.val + 1) (∑ j, a j • ({j.val + 1} : Multiset ℕ)) = a i
  rw [map_sum]
  change (∑ j : Fin k, Multiset.count (i.val + 1) (a j • ({j.val + 1} : Multiset ℕ))) = a i
  simp [Multiset.count_nsmul, Multiset.count_singleton, Fin.val_inj, mul_ite]

@[expose] def partitionOfMultiplicities {k : ℕ} (a : Fin k → ℕ) : Σ n, Nat.Partition n :=
  ⟨(multiplicityParts a).sum,
    ⟨multiplicityParts a, fun hj => (size_of_mem_multiplicityParts hj).1, rfl⟩⟩

theorem partitionOfMultiplicities_weight {k : ℕ} (a : Fin k → ℕ) :
    (partitionOfMultiplicities a).1 = ∑ i : Fin k, (i.val + 1) * a i := by
  simp [partitionOfMultiplicities, multiplicityParts, Multiset.sum_sum, Multiset.sum_nsmul,
    mul_comm]

theorem partitionOfMultiplicities_injective (k : ℕ) :
    Function.Injective (partitionOfMultiplicities (k := k)) := by
  intro a b h
  funext i
  simpa only [partitionOfMultiplicities, count_multiplicityParts] using
    congrArg (fun p : Σ n, Nat.Partition n => p.2.parts.count (i.val + 1)) h

theorem partition_eq_of_parts_eq {p p' : Σ n, Nat.Partition n}
    (h : p.2.parts = p'.2.parts) : p = p' := by
  obtain ⟨n, p⟩ := p
  obtain ⟨m, p'⟩ := p'
  have hn : n = m := p.parts_sum.symm.trans ((congrArg Multiset.sum h).trans p'.parts_sum)
  subst m
  exact congrArg (Sigma.mk n) (Nat.Partition.ext h)

theorem mem_range_partitionOfMultiplicities {p : Σ n, Nat.Partition n} {k : ℕ}
    (hp : p.1 ≤ k) : p ∈ Set.range (partitionOfMultiplicities (k := k)) := by
  let a : Fin k → ℕ := fun i => p.2.parts.count (i.val + 1)
  have hparts : multiplicityParts a = p.2.parts := by
    apply Multiset.ext.mpr
    intro j
    by_cases hj : 0 < j ∧ j ≤ k
    · let i : Fin k := ⟨j - 1, by omega⟩
      have hi : i.val + 1 = j := by dsimp [i]; omega
      simpa only [hi, a] using count_multiplicityParts a i
    · have h₁ : j ∉ multiplicityParts a := fun h => hj (size_of_mem_multiplicityParts h)
      have h₂ : j ∉ p.2.parts := fun h =>
        hj ⟨p.2.parts_pos h, (p.2.le_of_mem_parts h).trans hp⟩
      rw [Multiset.count_eq_zero_of_notMem h₁, Multiset.count_eq_zero_of_notMem h₂]
  exact ⟨a, partition_eq_of_parts_eq hparts⟩

@[expose] def multiplicityWeight {K : Type*} [Monoid K] (q : K) {k : ℕ} (a : Fin k → ℕ) : K :=
  q ^ (∑ i, (i.val + 1) * a i)

theorem multiplicityWeight_succ {K : Type*} [Monoid K] (q : K) {k : ℕ}
    (a : Fin (k + 1) → ℕ) :
    multiplicityWeight q (Fin.succFunEquiv ℕ k a).1 *
      (q ^ (k + 1)) ^ (Fin.succFunEquiv ℕ k a).2 = multiplicityWeight q a := by
  rw [Fin.succFunEquiv_apply]
  change q ^ (∑ i : Fin k, (i.val + 1) * a i.castSucc) * (q ^ (k + 1)) ^ a (Fin.last k) =
    q ^ (∑ i : Fin (k + 1), (i.val + 1) * a i)
  rw [← pow_mul, ← pow_add, Fin.sum_univ_castSucc]
  rfl

theorem hasSum_multiplicityWeights {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (multiplicityWeight (k := k) q) (qPochhammer q k)⁻¹ ∧
      Summable (fun a : Fin k → ℕ => ‖multiplicityWeight q a‖) := by
  induction k with
  | zero =>
    let _ : Unique (Fin 0 → ℕ) := ⟨⟨fun _ => 0⟩, fun _ => funext (fun i => Fin.elim0 i)⟩
    refine ⟨?_, Summable.of_finite⟩
    simpa only [multiplicityWeight, Finset.univ_eq_empty, Finset.sum_empty, pow_zero,
      qPochhammer_zero, inv_one] using hasSum_unique (multiplicityWeight (k := 0) q)
  | succ k ih =>
    let f := multiplicityWeight (k := k) q
    let g (j : ℕ) := (q ^ (k + 1)) ^ j
    have hlt : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    have hg : HasSum g (1 - q ^ (k + 1))⁻¹ := hasSum_geometric_of_norm_lt_one hlt
    have hgn : Summable (fun j => ‖g j‖) := by
      simpa only [g, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hm : Summable (fun x : (Fin k → ℕ) × ℕ => f x.1 * g x.2) :=
      summable_mul_of_summable_norm (f := f) (g := g) ih.2 hgn
    let e := Fin.succFunEquiv ℕ k
    constructor
    · have h : HasSum (fun x : (Fin k → ℕ) × ℕ => f x.1 * g x.2)
          ((qPochhammer q k)⁻¹ * (1 - q ^ (k + 1))⁻¹) := ih.1.mul hg hm
      rw [qPochhammer_succ, mul_inv]
      exact (e.hasSum_iff.mpr h).congr_fun fun a => (multiplicityWeight_succ q a).symm
    · have hfn : Summable (fun a : Fin k → ℕ => ‖‖f a‖‖) := by
        simpa only [norm_norm] using ih.2
      have hgn' : Summable (fun j => ‖‖g j‖‖) := by simpa only [norm_norm] using hgn
      have h : Summable (fun x : (Fin k → ℕ) × ℕ => ‖f x.1‖ * ‖g x.2‖) :=
        summable_mul_of_summable_norm (f := fun a => ‖f a‖) (g := fun j => ‖g j‖) hfn hgn'
      apply (e.summable_iff.mpr h).congr
      intro a
      change ‖f (e a).1‖ * ‖g (e a).2‖ = ‖multiplicityWeight q a‖
      rw [← norm_mul, multiplicityWeight_succ q]

theorem hasSum_partitionCutoff {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum ((Set.range (partitionOfMultiplicities (k := k))).indicator
      (fun p : Σ n, Nat.Partition n => q ^ p.1)) (qPochhammer q k)⁻¹ := by
  apply hasSum_subtype_iff_indicator.mp
  apply (Equiv.ofInjective _ (partitionOfMultiplicities_injective k)).hasSum_iff.mp
  simp only [Function.comp_def, Equiv.ofInjective_apply, partitionOfMultiplicities_weight]
  exact (hasSum_multiplicityWeights hq k).1

theorem summable_partitionWeights {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : Σ n, Nat.Partition n => ‖q ^ p.1‖) := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hr0 := (norm_nonneg q).trans_lt hqr
  obtain ⟨c, hc, hprod⟩ := exists_pos_le_qPochhammer hr0 hr
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  have hcut (k : ℕ) := hasSum_partitionCutoff hr' k
  apply summable_of_sum_le (c := c⁻¹) (fun p : Σ n, Nat.Partition n => norm_nonneg (q ^ p.1))
  intro s
  let k := s.sup Sigma.fst
  let w := (Set.range (partitionOfMultiplicities (k := k))).indicator
    (fun p : Σ n, Nat.Partition n => r ^ p.1)
  calc
    ∑ p ∈ s, ‖q ^ p.1‖ ≤ ∑ p ∈ s, w p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpk : p.1 ≤ k := Finset.le_sup (f := Sigma.fst) hp
      simp only [w, norm_pow, Set.indicator_of_mem (mem_range_partitionOfMultiplicities hpk)]
      exact pow_le_pow_left₀ (norm_nonneg q) hqr.le _
    _ ≤ ∑' p, w p := (hcut k).summable.sum_le_tsum _ (fun p _ =>
      Set.indicator_nonneg (fun _ _ => pow_nonneg hr0.le _) p)
    _ = (qPochhammer r k)⁻¹ := (hcut k).tsum_eq
    _ ≤ c⁻¹ := inv_anti₀ hc (hprod k)

theorem hasSum_partitionWeights {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : Σ n, Nat.Partition n => q ^ p.1) (durfeeSeries q) := by
  let w (p : Σ n, Nat.Partition n) := q ^ p.1
  let wCut (k : ℕ) := (Set.range (partitionOfMultiplicities (k := k))).indicator w
  have hw : Summable (fun p => ‖w p‖) := summable_partitionWeights hq
  have hlim : Tendsto (fun k => ∑' p, wCut k p) atTop (𝓝 (∑' p, w p)) := by
    apply tendsto_tsum_of_dominated_convergence hw
    · intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop p.1] with k hk
      exact (Set.indicator_of_mem (mem_range_partitionOfMultiplicities hk) w).symm
    · exact Eventually.of_forall fun k p => by
        by_cases hp : p ∈ Set.range (partitionOfMultiplicities (k := k))
        · simp only [wCut, Set.indicator_of_mem hp, le_refl]
        · simp only [wCut, Set.indicator_of_notMem hp, norm_zero, norm_nonneg]
  have hinv : Tendsto (fun k => (qPochhammer q k)⁻¹) atTop (𝓝 (∑' p, w p)) :=
    hlim.congr' (Eventually.of_forall fun k => (hasSum_partitionCutoff hq k).tsum_eq)
  obtain ⟨c, hc, hprod⟩ := exists_pos_le_norm_qPochhammer hq
  have hne (k : ℕ) : qPochhammer q k ≠ 0 :=
    norm_pos_iff.mp (hc.trans_le (hprod q le_rfl k))
  have hmul := (tendsto_durfeeSeries_mul_qPochhammer hq).mul hinv
  have heq (k : ℕ) : durfeeSeries q * qPochhammer q k * (qPochhammer q k)⁻¹ = durfeeSeries q := by
    rw [mul_assoc, mul_inv_cancel₀ (hne k), mul_one]
  have hlim' : Tendsto (fun _ : ℕ => durfeeSeries q) atTop (𝓝 (∑' p, w p)) := by
    simpa only [heq, one_mul] using hmul
  rw [tendsto_nhds_unique tendsto_const_nhds hlim']
  exact hw.of_norm.hasSum

/-- `P(q) = ∑_{n ≥ 0} p(n) q^n` for complex `‖q‖ < 1` [(1.4)]. -/
theorem hasSum_card_partition {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) (durfeeSeries q) := by
  apply (hasSum_partitionWeights hq).sigma
  intro n
  simpa using (hasSum_fintype (fun _ : Nat.Partition n => q ^ n))

/-- `P(q) = ∑_{n ≥ 0} p(n) q^n` for `0 < q < 1` [(1.4), Section 2.1]. -/
theorem hasSum_card_partition_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * q ^ n) (durfeeSeries q) := by
  have hq : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  apply Complex.hasSum_ofReal.mp
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, durfeeSeries_ofReal]
    using hasSum_card_partition hq

end EulerianModularity
