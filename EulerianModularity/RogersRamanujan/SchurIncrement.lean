/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.GapPartitions

/-! # The increment in Schur's cancellation and examples of gap partitions -/

public noncomputable section

namespace EulerianModularity

/-- The shift by five increases Schur's lower index by two. -/
theorem schur_increment_five (k : ℤ) : (2 * k + 5) / 2 = k + 2 := by
  omega

/-- Five is the only odd natural increment that raises this index by two. -/
theorem schur_odd_increment_eq_five (k : ℤ) (d : ℕ) (hd : Odd d)
    (h : (2 * k + (d : ℤ)) / 2 = k + 2) : d = 5 := by
  obtain ⟨j, hj⟩ := hd
  omega

/-- The partition `(11, 6, 2)` contributes to both Rogers–Ramanujan series. -/
theorem gapPartitions_eleven_six_two :
    ({11, 6, 2} : Finset ℕ) ∈ gapPartitions 0 12 ∧
      ({11, 6, 2} : Finset ℕ) ∈ gapPartitions 1 12 := by
  norm_num [gapPartitions, Finset.subset_iff, Finset.forall_mem_insert]

/-- The partition `(9, 5, 1)` contributes to `G` but not `H`, because it contains `1`. -/
theorem gapPartitions_nine_five_one :
    ({9, 5, 1} : Finset ℕ) ∈ gapPartitions 0 10 ∧
      ({9, 5, 1} : Finset ℕ) ∉ gapPartitions 1 10 := by
  norm_num [gapPartitions, Finset.subset_iff, Finset.forall_mem_insert]

end EulerianModularity
