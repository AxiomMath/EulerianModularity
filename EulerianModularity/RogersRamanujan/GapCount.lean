/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Durfee.DurfeeSquare

/-!
# Generating functions for partitions with gaps at least two

Subtract the staircase `1 + ε, 3 + ε, …, 2n - 1 + ε` from the increasing list of parts.
The resulting weakly increasing list, read backwards, gives the row lengths of a Young diagram.
Reading by columns then gives the reciprocal `q`-Pochhammer factor of Section 2.2.
-/

public noncomputable section

namespace EulerianModularity

open YoungDiagram

/-- Finite sets of parts with gaps at least two and every part at least `1 + ε`. -/
abbrev GapPartition (ε : ℕ) :=
  {S : Finset ℕ // (∀ x ∈ S, 1 + ε ≤ x) ∧ ∀ x ∈ S, x + 1 ∉ S}

/-- Gap partitions with exactly `n` parts. -/
abbrev FixedGapPartition (ε n : ℕ) := {S : GapPartition ε // S.1.card = n}

/-- Weight of a gap partition (the sum, rather than the number, of its parts). -/
def gapPartitionWeight {ε : ℕ} (S : GapPartition ε) : ℕ := ∑ x ∈ S.1, x

private def part {ε n : ℕ} (S : FixedGapPartition ε n) : Fin n ↪o ℕ :=
  S.1.1.orderEmbOfFin S.2

private theorem mem_part {ε n : ℕ} (S : FixedGapPartition ε n) (i : Fin n) :
    part S i ∈ S.1.1 := by
  have h := Set.ext_iff.mp (S.1.1.range_orderEmbOfFin S.2) (part S i)
  exact h.mp (Set.mem_range_self i)

private theorem part_gap {ε n : ℕ} (S : FixedGapPartition ε n) {i j : Fin n} (h : i < j) :
    part S i + 2 ≤ part S j := by
  have hlt : part S i < part S j := (part S).strictMono h
  have hne : part S i + 1 ≠ part S j := fun e =>
    S.1.2.2 _ (mem_part S i) (e.symm ▸ mem_part S j)
  omega

private def step (ε : ℕ) (i : ℕ) : ℕ := 2 * i + (1 + ε)

private theorem step_le_part {ε n : ℕ} (S : FixedGapPartition ε n) (i : Fin n) :
    step ε i ≤ part S i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simpa [step] using S.1.2.1 _ (mem_part S 0)
    | succ i ih =>
      have h := part_gap S (show i.castSucc < i.succ from Nat.lt_succ_self _)
      simp only [step, Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega

private def residual {ε n : ℕ} (S : FixedGapPartition ε n) (i : Fin n) : ℕ :=
  part S i - step ε i

private theorem residual_mono {ε n : ℕ} (S : FixedGapPartition ε n) :
    Monotone (residual S) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have h := part_gap S (show i.castSucc < i.succ from Nat.lt_succ_self _)
    simp only [residual, step, Fin.val_castSucc, Fin.val_succ]
    omega

private theorem sorted_residualRows {ε n : ℕ} (S : FixedGapPartition ε n) :
    (List.ofFn fun i => residual S i.rev).SortedGE := by
  apply List.Pairwise.sortedGE
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact residual_mono S (Fin.rev_anti (show (⟨i, by simpa using hi⟩ : Fin n) ≤
    ⟨j, by simpa using hj⟩ from hij.le))

private def subtractStaircase {ε n : ℕ} (S : FixedGapPartition ε n) : BoundedHeightDiagram n :=
  ⟨ofRowLens _ (sorted_residualRows S), fun i j h => by
    obtain ⟨hi, _⟩ := mem_ofRowLens.mp h
    simpa using hi⟩

private theorem rowLen_subtractStaircase {ε n : ℕ} (S : FixedGapPartition ε n) (i : Fin n) :
    (subtractStaircase S).1.rowLen i = residual S i.rev := by
  simpa [subtractStaircase] using
    (rowLen_ofRowLens (hw := sorted_residualRows S) ⟨i, by simp⟩)

private def stairPart {n : ℕ} (ε : ℕ) (D : BoundedHeightDiagram n) (i : Fin n) : ℕ :=
  D.1.rowLen i.rev + step ε i

private theorem stairPart_gap {ε n : ℕ} (D : BoundedHeightDiagram n) {i j : Fin n} (h : i < j) :
    stairPart ε D i + 2 ≤ stairPart ε D j := by
  have h' := D.1.rowLen_anti _ _ (Fin.rev_anti h.le)
  change i.val < j.val at h
  simp only [stairPart, step]
  omega

private theorem strictMono_stairPart {ε n : ℕ} (D : BoundedHeightDiagram n) :
    StrictMono (stairPart ε D) := fun _ _ h => by
  have := stairPart_gap D h (ε := ε)
  omega

private def stairPartEmb {n : ℕ} (ε : ℕ) (D : BoundedHeightDiagram n) : Fin n ↪ ℕ :=
  ⟨stairPart ε D, (strictMono_stairPart D).injective⟩

private def addStaircase {n : ℕ} (ε : ℕ) (D : BoundedHeightDiagram n) : FixedGapPartition ε n := by
  let S := Finset.univ.map (stairPartEmb ε D)
  refine ⟨⟨S, ?_, ?_⟩, by simp [S]⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    change 1 + ε ≤ stairPart ε D i
    simp only [stairPart, step]
    omega
  · intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx'
    change stairPart ε D j = stairPart ε D i + 1 at hj
    rcases lt_trichotomy i j with h | rfl | h
    · have := stairPart_gap D h (ε := ε)
      omega
    · omega
    · have := stairPart_gap D h (ε := ε)
      omega

private theorem part_addStaircase {ε n : ℕ} (D : BoundedHeightDiagram n) (i : Fin n) :
    part (addStaircase ε D) i = stairPart ε D i := by
  symm
  apply congrFun (Finset.orderEmbOfFin_unique (addStaircase ε D).2 ?_ ?_) i
  · intro j
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · exact strictMono_stairPart D

private theorem add_subtractStaircase {ε n : ℕ} (S : FixedGapPartition ε n) :
    addStaircase ε (subtractStaircase S) = S := by
  apply Subtype.ext
  apply Subtype.ext
  ext x
  simp only [addStaircase, Finset.mem_map, Finset.mem_univ, true_and]
  have h (i : Fin n) : stairPart ε (subtractStaircase S) i = part S i := by
    rw [stairPart, rowLen_subtractStaircase, Fin.rev_involutive, residual,
      Nat.sub_add_cancel (step_le_part S i)]
  change (∃ i, stairPart ε (subtractStaircase S) i = x) ↔ x ∈ S.1.1
  simp only [h]
  exact Set.ext_iff.mp (S.1.1.range_orderEmbOfFin S.2) x

private theorem subtract_addStaircase {ε n : ℕ} (D : BoundedHeightDiagram n) :
    subtractStaircase (addStaircase ε D) = D := by
  apply Subtype.ext
  ext ⟨i, j⟩
  simp only [mem_cells]
  by_cases hi : i < n
  · have hrow : (subtractStaircase (addStaircase ε D)).1.rowLen (⟨i, hi⟩ : Fin n) =
        D.1.rowLen i := by
      rw [rowLen_subtractStaircase, residual, part_addStaircase, stairPart, Fin.rev_involutive,
        Nat.add_sub_cancel]
    simp only [mem_iff_lt_rowLen, hrow]
  · exact iff_of_false (fun h => hi ((subtractStaircase (addStaircase ε D)).2 _ _ h))
      (fun h => hi (D.2 _ _ h))

/-- Subtracting the staircase gives a bijection to Young diagrams with at most `n` rows. -/
def gapPartitionEquivDiagram (ε n : ℕ) : FixedGapPartition ε n ≃ BoundedHeightDiagram n where
  toFun := subtractStaircase
  invFun := addStaircase ε
  left_inv := add_subtractStaircase
  right_inv := subtract_addStaircase

private theorem sum_steps (ε n : ℕ) : ∑ i : Fin n, step ε i = n ^ 2 + ε * n := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, step]; ring

private theorem card_eq_sum_rows {n : ℕ} (D : BoundedHeightDiagram n) :
    D.1.card = ∑ i : Fin n, D.1.rowLen i := by
  rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card]
  have hf : ∀ c ∈ D.1.cells, c.1 ∈ Finset.range n := by
    rintro ⟨i, j⟩ h
    exact Finset.mem_range.mpr (D.2 i j h)
  rw [Finset.card_eq_sum_card_fiberwise hf]
  apply Finset.sum_congr rfl
  intro i _
  exact (rowLen_eq_card D.1).symm

/-- The removed staircase has weight `n² + ε * n`. -/
theorem gapPartitionEquivDiagram_weight {ε n : ℕ} (S : FixedGapPartition ε n) :
    gapPartitionWeight S.1 = n ^ 2 + ε * n + (gapPartitionEquivDiagram ε n S).1.card := by
  let D := gapPartitionEquivDiagram ε n S
  have h := congrArg (fun T : FixedGapPartition ε n => gapPartitionWeight T.1)
    ((gapPartitionEquivDiagram ε n).symm_apply_apply S)
  change (∑ x ∈ Finset.univ.map (stairPartEmb ε D), x) = _ at h
  rw [Finset.sum_map] at h
  change (∑ i : Fin n, (D.1.rowLen i.rev + step ε i)) = _ at h
  have hrev : (∑ i : Fin n, D.1.rowLen i.rev) = ∑ i : Fin n, D.1.rowLen i :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n => D.1.rowLen i)
  rw [Finset.sum_add_distrib, hrev, sum_steps, ← card_eq_sum_rows D] at h
  exact h.symm.trans (add_comm _ _)

/-- Generating function for gap partitions with `n` parts and minimum allowed part `1 + ε`. -/
theorem hasSum_fixedGapPartition {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ε n : ℕ) :
    HasSum (fun S : FixedGapPartition ε n => q ^ gapPartitionWeight S.1)
      (q ^ (n ^ 2 + ε * n) / qPochhammer q n) := by
  rw [div_eq_mul_inv]
  have h := (hasSum_boundedHeightDiagram hq0 hq1 n).mul_left (q ^ (n ^ 2 + ε * n))
  apply ((gapPartitionEquivDiagram ε n).hasSum_iff.mpr h).congr_fun
  intro S
  simp only [Function.comp_apply, gapPartitionEquivDiagram_weight, pow_add]

/-- `G`'s `n`-th summand counts gap partitions with exactly `n` positive parts. -/
theorem hasSum_fixedGapPartition_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun S : FixedGapPartition 0 n => q ^ gapPartitionWeight S.1)
      (q ^ (n ^ 2) / qPochhammer q n) := by
  simpa using hasSum_fixedGapPartition hq0 hq1 0 n

/-- `H`'s `n`-th summand counts gap partitions with `n` parts, none equal to one. -/
theorem hasSum_fixedGapPartition_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun S : FixedGapPartition 1 n => q ^ gapPartitionWeight S.1)
      (q ^ (n ^ 2 + n) / qPochhammer q n) := by
  simpa using hasSum_fixedGapPartition hq0 hq1 1 n

private theorem hasSum_gapPartition_of_hasSum {q : ℝ} (hq0 : 0 < q) {ε : ℕ} {g : ℕ → ℝ} {a : ℝ}
    (hg : HasSum g a)
    (h : ∀ n, HasSum (fun S : FixedGapPartition ε n => q ^ gapPartitionWeight S.1) (g n)) :
    HasSum (fun S : GapPartition ε => q ^ gapPartitionWeight S) a := by
  let e := Equiv.sigmaFiberEquiv (fun S : GapPartition ε => S.1.card)
  let f (p : Σ n, FixedGapPartition ε n) : ℝ := q ^ gapPartitionWeight p.2.1
  have hf : Summable f := by
    refine (summable_sigma_of_nonneg (fun p => pow_nonneg hq0.le _)).mpr
      ⟨fun n => (h n).summable, ?_⟩
    simpa only [(h _).tsum_eq] using hg.summable
  exact e.hasSum_iff.mp (hg.sigma_of_hasSum (f := f) h hf)

/-- `G(q)` is the generating function for gap partitions with positive parts. -/
theorem hasSum_gapPartition_rogersRamanujanG {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun S : GapPartition 0 => q ^ gapPartitionWeight S) (rogersRamanujanG q) :=
  hasSum_gapPartition_of_hasSum hq0 (summable_rogersRamanujanG_real hq0 hq1).hasSum
    (hasSum_fixedGapPartition_zero hq0 hq1)

/-- `H(q)` is the generating function for gap partitions with no part equal to one. -/
theorem hasSum_gapPartition_rogersRamanujanH {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun S : GapPartition 1 => q ^ gapPartitionWeight S) (rogersRamanujanH q) :=
  hasSum_gapPartition_of_hasSum hq0 (summable_rogersRamanujanH_real hq0 hq1).hasSum
    (hasSum_fixedGapPartition_one hq0 hq1)

end EulerianModularity
