/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Durfee.DurfeeSquare

/-!
# The example of Figure 1

The partition `(7, 5, 4, 2, 1)` of `19` has Durfee square of side `3`. Read by rows, the cells to
the right of the square form `(4, 2, 1)` and the rows below it form `(2, 1)`, so
`19 = 3² + 7 + 3` [Figure 1].
-/

public section

namespace EulerianModularity

/-- The partition `(7, 5, 4, 2, 1)` of `19` of Figure 1. -/
def figureOnePartition : Nat.Partition 19 := ⟨{7, 5, 4, 2, 1}, by decide, by decide⟩

/-- The partition of Figure 1 has Durfee square of side `3`. -/
theorem durfeeSide_figureOnePartition : durfeeSide figureOnePartition = 3 := by
  rw [durfeeSide_eq_iff]
  simp only [YoungDiagram.ofPartition, figureOnePartition, Multiset.insert_eq_cons, ge_iff_le,
    YoungDiagram.mem_ofRowLens, Multiset.length_sort, Multiset.card_cons, Multiset.card_singleton,
    Nat.reduceAdd, Nat.reduceLT, exists_true_left, not_lt]
  have hs : ((7 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ {1} : Multiset ℕ).sort fun x1 x2 => x2 ≤ x1) =
      [7, 5, 4, 2, 1] := by
    rw [show (7 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ {1} : Multiset ℕ) =
      (([7, 5, 4, 2, 1] : List ℕ) : Multiset ℕ) from rfl, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  simp only [hs]
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  interval_cases i <;> exact ⟨by omega, by simp; omega⟩

private theorem mem_figureOnePartition {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition figureOnePartition ↔
      ∃ h : i < 5, j < [7, 5, 4, 2, 1][i] := by
  have hs : ((7 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ {1} : Multiset ℕ).sort fun x1 x2 => x2 ≤ x1) =
      [7, 5, 4, 2, 1] := by
    rw [show (7 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ {1} : Multiset ℕ) =
      (([7, 5, 4, 2, 1] : List ℕ) : Multiset ℕ) from rfl, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  simp only [YoungDiagram.ofPartition, figureOnePartition, Multiset.insert_eq_cons,
    YoungDiagram.mem_ofRowLens]
  simp only [hs]
  rfl

/-- The pieces of Figure 1: read by rows, the cells to the right of the square of side `3` form
`(4, 2, 1)`, the rows below it form `(2, 1)`, and `19 = 3² + 7 + 3`. -/
theorem figureOnePartition_pieces :
    (∀ i : Fin 3, ∀ j, (i.1, 3 + j) ∈ YoungDiagram.ofPartition figureOnePartition ↔
        j < [4, 2, 1][i]) ∧
      (∀ i : Fin 2, ∀ j, (3 + i.1, j) ∈ YoungDiagram.ofPartition figureOnePartition ↔
        j < [2, 1][i]) ∧
      (∀ i j, 5 ≤ i → (i, j) ∉ YoungDiagram.ofPartition figureOnePartition) ∧
      19 = 3 ^ 2 + (4 + 2 + 1) + (2 + 1) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j hi => ?_, by norm_num⟩
  · rw [mem_figureOnePartition]
    fin_cases i <;> simp <;> omega
  · rw [mem_figureOnePartition]
    fin_cases i <;> simp
  · rw [mem_figureOnePartition]
    rintro ⟨h, -⟩
    omega

end EulerianModularity
