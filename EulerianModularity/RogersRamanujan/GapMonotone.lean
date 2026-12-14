/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.GapPartitions

/-!
# The gap polynomials increase with the cutoff

For `0 ≤ q`, the polynomials `X_L^{(ε)}(q)` increase with `L`, and every gap partition with
parts at least `1 + ε` is counted by `X_L^{(ε)}` as soon as `L` exceeds its largest part
[Section 6.1]. Together with `tendsto_gapPolynomial_zero` and `tendsto_gapPolynomial_one`, this
is the statement that the `X_L^{(ε)}` increase to `G(q)` and `H(q)`.
-/

public noncomputable section

namespace EulerianModularity

/-- A gap partition with parts in `[1 + ε, ∞)` lies in `gapPartitions ε L` once every part is
less than `L`. -/
theorem mem_gapPartitions_of_lt {ε L : ℕ} {S : Finset ℕ} (hgap : ∀ x ∈ S, x + 1 ∉ S)
    (hlow : ∀ x ∈ S, 1 + ε ≤ x) (hhigh : ∀ x ∈ S, x < L) : S ∈ gapPartitions ε L := by
  simp only [gapPartitions, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun x hx => Finset.mem_Icc.mpr ⟨hlow x hx, ?_⟩, hgap⟩
  have := hhigh x hx
  omega

theorem gapPartitions_mono (ε : ℕ) {L L' : ℕ} (h : L ≤ L') :
    gapPartitions ε L ⊆ gapPartitions ε L' := by
  intro S hS
  simp only [gapPartitions, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  refine ⟨hS.1.trans (Finset.Icc_subset_Icc le_rfl (by omega)), hS.2⟩

/-- `X_L^{(ε)}(q)` is monotone in `L` for `q ≥ 0`. -/
theorem gapPolynomial_mono (ε : ℕ) {q : ℝ} (hq : 0 ≤ q) : Monotone (gapPolynomial ε q) := by
  intro L L' h
  exact Finset.sum_le_sum_of_subset_of_nonneg (gapPartitions_mono ε h)
    fun S _ _ => pow_nonneg hq _

end EulerianModularity
