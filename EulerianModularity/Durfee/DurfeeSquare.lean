/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Durfee.PartitionCount
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# The Durfee decomposition of a partition

Cut a Ferrers diagram along the right and bottom edges of its largest `n` by `n + k`
rectangle. Transposing the right piece gives two independent diagrams of bounded width.
The square case `k = 0` recovers the partition generating function of Section 2.1.
-/

public noncomputable section

namespace EulerianModularity

open YoungDiagram

/-- Young diagrams whose parts are at most `n`. -/
abbrev BoundedWidthDiagram (n : ℕ) := {D : YoungDiagram // ∀ i j, (i, j) ∈ D → j < n}

/-- Young diagrams with at most `n` rows. -/
abbrev BoundedHeightDiagram (n : ℕ) := {D : YoungDiagram // ∀ i j, (i, j) ∈ D → i < n}

/-- Reading by columns instead of rows interchanges the two bounds. -/
def boundedHeightEquivWidth (n : ℕ) : BoundedHeightDiagram n ≃ BoundedWidthDiagram n where
  toFun D := ⟨D.1.transpose, fun i j h => D.2 j i (mem_transpose.mp h)⟩
  invFun D := ⟨D.1.transpose, fun i j h => D.2 j i (mem_transpose.mp h)⟩
  left_inv D := Subtype.ext (transpose_transpose D.1)
  right_inv D := Subtype.ext (transpose_transpose D.1)

@[simp]
theorem card_boundedHeightEquivWidth {n : ℕ} (D : BoundedHeightDiagram n) :
    (boundedHeightEquivWidth n D).1.card = D.1.card := card_transpose _

private def diagramEquivPartition : YoungDiagram ≃ (Σ m, Nat.Partition m) where
  toFun D := ⟨D.card, D.toPartition rfl⟩
  invFun p := ofPartition p.2
  left_inv D := ofPartition_toPartition rfl
  right_inv := by
    rintro ⟨m, p⟩
    apply partition_eq_of_parts_eq
    simp [toPartition]

private theorem width_iff_parts {D : YoungDiagram} {n : ℕ} :
    (∀ i j, (i, j) ∈ D → j < n) ↔ ∀ j ∈ (D.toPartition rfl).parts, j ≤ n := by
  change (∀ i j, (i, j) ∈ D → j < n) ↔ ∀ j ∈ (D.rowLens : Multiset ℕ), j ≤ n
  simp only [Multiset.mem_coe]
  constructor
  · intro h j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    by_contra! hi
    exact (Nat.lt_irrefl n) (h i n (mem_iff_lt_rowLen.mpr hi))
  · intro h i j hij
    have hi : i ∈ List.range (D.colLen 0) := List.mem_range.mpr <|
      mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le j) hij)
    exact (mem_iff_lt_rowLen.mp hij).trans_le (h _ (List.mem_map_of_mem hi))

private theorem mem_range_multiplicities_iff {p : Σ m, Nat.Partition m} {n : ℕ} :
    p ∈ Set.range (partitionOfMultiplicities (k := n)) ↔ ∀ j ∈ p.2.parts, j ≤ n := by
  constructor
  · rintro ⟨v, rfl⟩ j hj
    exact (size_of_mem_multiplicityParts hj).2
  · intro h
    let a : Fin n → ℕ := fun i => p.2.parts.count (i.val + 1)
    refine ⟨a, partition_eq_of_parts_eq (Multiset.ext.mpr fun j => ?_)⟩
    change (multiplicityParts a).count j = p.2.parts.count j
    by_cases hj : 0 < j ∧ j ≤ n
    · let i : Fin n := ⟨j - 1, by omega⟩
      have hi : i.val + 1 = j := by dsimp [i]; omega
      simpa only [a, hi] using count_multiplicityParts a i
    · rw [Multiset.count_eq_zero_of_notMem (fun h' => hj (size_of_mem_multiplicityParts h')),
        Multiset.count_eq_zero_of_notMem (fun h' => hj ⟨p.2.parts_pos h', h j h'⟩)]

private def boundedWidthEquivMultiplicities (n : ℕ) : BoundedWidthDiagram n ≃ (Fin n → ℕ) :=
  (diagramEquivPartition.subtypeEquiv (fun D => width_iff_parts.trans
    (mem_range_multiplicities_iff (p := diagramEquivPartition D)).symm)).trans
      (Equiv.ofInjective _ (partitionOfMultiplicities_injective n)).symm

private theorem boundedWidthEquivMultiplicities_weight {n : ℕ} (D : BoundedWidthDiagram n) :
    (partitionOfMultiplicities (boundedWidthEquivMultiplicities n D)).1 = D.1.card := by
  have h := (Equiv.ofInjective _ (partitionOfMultiplicities_injective n)).apply_symm_apply
    ((diagramEquivPartition.subtypeEquiv (fun D => width_iff_parts.trans
      (mem_range_multiplicities_iff (p := diagramEquivPartition D)).symm)) D)
  exact congrArg (fun p => p.val.1) h

/-- Independent multiplicities of the allowed parts give the reciprocal finite product. -/
theorem hasSum_boundedWidthDiagram {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun D : BoundedWidthDiagram n => q ^ D.1.card) (qPochhammer q n)⁻¹ := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have h := (boundedWidthEquivMultiplicities n).hasSum_iff.mpr (hasSum_multiplicityWeights hq n).1
  refine h.congr_fun fun D => ?_
  change q ^ _ = q ^ _
  congr 1
  rw [← partitionOfMultiplicities_weight, boundedWidthEquivMultiplicities_weight]

/-- The generating function for diagrams with at most `n` rows, by reading them by columns. -/
theorem hasSum_boundedHeightDiagram {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun D : BoundedHeightDiagram n => q ^ D.1.card) (qPochhammer q n)⁻¹ := by
  simpa [Function.comp_def] using
    (boundedHeightEquivWidth n).hasSum_iff.mpr (hasSum_boundedWidthDiagram hq0 hq1 n)

private def shiftCells (a b : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c => (a + c.1, b + c.2), by rintro ⟨i, j⟩ ⟨u, v⟩ h; simp_all⟩

private theorem mem_shiftCells {a b i j : ℕ} {s : Finset (ℕ × ℕ)} :
    (i, j) ∈ s.map (shiftCells a b) ↔ a ≤ i ∧ b ≤ j ∧ (i - a, j - b) ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, h, e⟩
    change (a + u, b + v) = (i, j) at e
    cases e
    simpa using h
  · rintro ⟨hi, hj, h⟩
    exact ⟨_, h, Prod.ext (Nat.add_sub_of_le hi) (Nat.add_sub_of_le hj)⟩

private def unshift (D : YoungDiagram) (a b : ℕ) : YoungDiagram where
  cells := (D.cells.filter fun c => a ≤ c.1 ∧ b ≤ c.2).image fun c => (c.1 - a, c.2 - b)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨u, v⟩ ⟨hi : u ≤ i, hj : v ≤ j⟩ h
    obtain ⟨⟨x, y⟩, hx, e⟩ := Finset.mem_image.mp h
    obtain ⟨hxD, hax, hby⟩ := Finset.mem_filter.mp hx
    change (x - a, y - b) = (i, j) at e
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    dsimp at ex ey hax hby
    exact Finset.mem_image.mpr ⟨(a + u, b + v), Finset.mem_filter.mpr
      ⟨D.up_left_mem (by omega) (by omega) hxD, by simp⟩, by simp⟩

private theorem mem_unshift {D : YoungDiagram} {a b i j : ℕ} :
    (i, j) ∈ unshift D a b ↔ (a + i, b + j) ∈ D := by
  change (i, j) ∈ (D.cells.filter _).image _ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, h, e⟩
    obtain ⟨hD, hx, hy⟩ := Finset.mem_filter.mp h
    change (x - a, y - b) = (i, j) at e
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    dsimp at ex ey hx hy
    rwa [show a + i = x by omega, show b + j = y by omega]
  · intro h
    exact ⟨(a + i, b + j), Finset.mem_filter.mpr ⟨h, by simp⟩, by simp⟩

private def rectangleCells (n w : ℕ) : Finset (ℕ × ℕ) := (Finset.range n) ×ˢ (Finset.range w)

private theorem mem_rectangleCells {n w i j : ℕ} :
    (i, j) ∈ rectangleCells n w ↔ i < n ∧ j < w := by simp [rectangleCells]

private def glueCells {n w : ℕ} (R : BoundedHeightDiagram n) (B : BoundedWidthDiagram w) :=
  rectangleCells n w ∪ R.1.cells.map (shiftCells 0 w) ∪ B.1.cells.map (shiftCells n 0)

private theorem mem_glueCells {n w i j : ℕ} {R : BoundedHeightDiagram n}
    {B : BoundedWidthDiagram w} :
    (i, j) ∈ glueCells R B ↔
      i < n ∧ j < w ∨ w ≤ j ∧ (i, j - w) ∈ R.1 ∨ n ≤ i ∧ (i - n, j) ∈ B.1 := by
  rw [glueCells, Finset.mem_union, Finset.mem_union, mem_rectangleCells, mem_shiftCells,
    mem_shiftCells]
  simp [or_assoc]

private def glue {n w : ℕ} (R : BoundedHeightDiagram n)
    (B : BoundedWidthDiagram w) : YoungDiagram where
  cells := glueCells R B
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨u, v⟩ ⟨hi : u ≤ i, hj : v ≤ j⟩ h
    change (u, v) ∈ glueCells R B
    rw [mem_glueCells]
    change (i, j) ∈ glueCells R B at h
    rcases mem_glueCells.mp h with h | ⟨hw, hR⟩ | ⟨hn, hB⟩
    · exact Or.inl ⟨hi.trans_lt h.1, hj.trans_lt h.2⟩
    · have hu := hi.trans_lt (R.2 _ _ hR)
      by_cases hv : v < w
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr (Or.inl ⟨by omega, R.1.up_left_mem hi (by omega) hR⟩)
    · have hv := hj.trans_lt (B.2 _ _ hB)
      by_cases hu : u < n
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr (Or.inr ⟨by omega, B.1.up_left_mem (by omega) hj hB⟩)

private theorem card_glue {n w : ℕ} (R : BoundedHeightDiagram n) (B : BoundedWidthDiagram w) :
    (glue R B).card = n * w + R.1.card + B.1.card := by
  have hR : Disjoint (rectangleCells n w) (R.1.cells.map (shiftCells 0 w)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    exact (mem_rectangleCells.mp h1).2.not_ge (mem_shiftCells.mp h2).2.1
  have hB : Disjoint (rectangleCells n w ∪ R.1.cells.map (shiftCells 0 w))
      (B.1.cells.map (shiftCells n 0)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    have hi := (mem_shiftCells.mp h2).1
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact (mem_rectangleCells.mp h1).1.not_ge hi
    · exact (R.2 _ _ (mem_shiftCells.mp h1).2.2).not_ge (by simpa using hi)
  change (glueCells R B).card = _
  rw [glueCells, Finset.card_union_of_disjoint hB, Finset.card_union_of_disjoint hR]
  simp [rectangleCells]

/-- Height of the largest upper-left rectangle of height `n` and width `n + k`.
Height zero is allowed, even when `k` is positive. -/
def durfeeRectangleHeight (D : YoungDiagram) (k : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, (n, n + k) ∉ D from
    ⟨D.colLen 0, fun h => (Nat.lt_irrefl _) (mem_iff_lt_colLen.mp
      (D.up_left_mem le_rfl (Nat.zero_le _) h))⟩)

private theorem height_eq_iff {D : YoungDiagram} {k n : ℕ} :
    durfeeRectangleHeight D k = n ↔ (n, n + k) ∉ D ∧
      ∀ i j, i < n → j < n + k → (i, j) ∈ D := by
  rw [durfeeRectangleHeight, Nat.find_eq_iff]
  constructor
  · rintro ⟨hout, hin⟩
    push Not at hin
    refine ⟨hout, fun i j hi hj => ?_⟩
    have hn : n - 1 < n := by omega
    exact D.up_left_mem (by omega) (by omega) (hin (n - 1) hn)
  · rintro ⟨hout, hin⟩
    exact ⟨hout, fun i hi h => h (hin i (i + k) hi (by omega))⟩

/-- The two pieces outside a Durfee rectangle, read by columns on the right and by rows below. -/
def durfeeRectangleEquiv (k n : ℕ) :
    {D : YoungDiagram // durfeeRectangleHeight D k = n} ≃
      BoundedWidthDiagram n × BoundedWidthDiagram (n + k) := by
  let right (D : {D : YoungDiagram // durfeeRectangleHeight D k = n}) : BoundedHeightDiagram n :=
    ⟨unshift D.1 0 (n + k), fun i j h => by
      by_contra! hi
      exact (height_eq_iff.mp D.2).1 (D.1.up_left_mem (by simpa using hi)
        (Nat.le_add_right _ _) (mem_unshift.mp h))⟩
  let below (D : {D : YoungDiagram // durfeeRectangleHeight D k = n}) :
      BoundedWidthDiagram (n + k) :=
    ⟨unshift D.1 n 0, fun i j h => by
      by_contra! hj
      exact (height_eq_iff.mp D.2).1 (D.1.up_left_mem (Nat.le_add_right _ _)
        (by simpa using hj) (mem_unshift.mp h))⟩
  have hglue (R : BoundedHeightDiagram n) (B : BoundedWidthDiagram (n + k)) :
      durfeeRectangleHeight (glue R B) k = n := by
    apply height_eq_iff.mpr
    refine ⟨?_, fun i j hi hj => mem_glueCells.mpr (Or.inl ⟨hi, hj⟩)⟩
    intro h
    rcases mem_glueCells.mp h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact (Nat.lt_irrefl _) h.1
    · exact (Nat.lt_irrefl _) (R.2 _ _ h)
    · exact (Nat.lt_irrefl _) (B.2 _ _ h)
  refine {
    toFun := fun D => (boundedHeightEquivWidth n (right D), below D)
    invFun := fun p => ⟨glue ((boundedHeightEquivWidth n).symm p.1) p.2, hglue _ _⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro D
    apply Subtype.ext
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    simp only [Equiv.symm_apply_apply, mem_cells]
    change (i, j) ∈ glueCells (right D) (below D) ↔ _
    rw [mem_glueCells]
    change _ ∨ _ ∧ (i, j - (n + k)) ∈ unshift D.1 0 (n + k) ∨
      _ ∧ (i - n, j) ∈ unshift D.1 n 0 ↔ _
    simp only [mem_unshift, zero_add]
    constructor
    · rintro (⟨hi, hj⟩ | ⟨hj, h⟩ | ⟨hi, h⟩)
      · exact (height_eq_iff.mp D.2).2 i j hi hj
      · simpa only [Nat.add_sub_of_le hj] using h
      · simpa only [Nat.add_sub_of_le hi] using h
    · intro h
      by_cases hi : i < n
      · by_cases hj : j < n + k
        · exact Or.inl ⟨hi, hj⟩
        · have hj' := Nat.le_of_not_gt hj
          exact Or.inr (Or.inl ⟨hj', by rwa [Nat.add_sub_of_le hj']⟩)
      · have hi' := Nat.le_of_not_gt hi
        exact Or.inr (Or.inr ⟨hi', by rwa [Nat.add_sub_of_le hi']⟩)
  · rintro ⟨R, B⟩
    let R' := (boundedHeightEquivWidth n).symm R
    have hR : right ⟨glue R' B, hglue R' B⟩ = R' := by
      apply Subtype.ext
      apply YoungDiagram.ext
      ext ⟨i, j⟩
      simp only [mem_cells]
      change (i, j) ∈ unshift (glue R' B) 0 (n + k) ↔ (i, j) ∈ R'.1
      rw [mem_unshift, zero_add]
      change (i, n + k + j) ∈ glueCells R' B ↔ _
      simp only [mem_glueCells, Nat.add_sub_cancel_left]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · omega
        · exact h
        · have := B.2 _ _ h; omega
      · exact fun h => Or.inr (Or.inl ⟨Nat.le_add_right _ _, h⟩)
    have hB : below ⟨glue R' B, hglue R' B⟩ = B := by
      apply Subtype.ext
      apply YoungDiagram.ext
      ext ⟨i, j⟩
      simp only [mem_cells]
      change (i, j) ∈ unshift (glue R' B) n 0 ↔ (i, j) ∈ B.1
      rw [mem_unshift, zero_add]
      change (n + i, j) ∈ glueCells R' B ↔ _
      simp only [mem_glueCells, Nat.add_sub_cancel_left]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · omega
        · have := R'.2 _ _ h; omega
        · exact h
      · exact fun h => Or.inr (Or.inr ⟨Nat.le_add_right _ _, h⟩)
    exact Prod.ext ((congrArg (boundedHeightEquivWidth n) hR).trans
      ((boundedHeightEquivWidth n).apply_symm_apply R)) hB

/-- The total weight is the area of the rectangle plus the weights of the two pieces. -/
theorem durfeeRectangleEquiv_card {k n : ℕ}
    (D : {D : YoungDiagram // durfeeRectangleHeight D k = n}) :
    D.1.card = n * (n + k) + ((durfeeRectangleEquiv k n D).1 : BoundedWidthDiagram n).1.card +
      (durfeeRectangleEquiv k n D).2.1.card := by
  let e := durfeeRectangleEquiv k n
  have h := congrArg (fun d => d.val.card) (e.symm_apply_apply D)
  change (glue ((boundedHeightEquivWidth n).symm (e D).1) (e D).2).card = _ at h
  rw [card_glue] at h
  have hR := card_boundedHeightEquivWidth ((boundedHeightEquivWidth n).symm (e D).1)
  rw [Equiv.apply_symm_apply] at hR
  rw [← h, ← hR]

/-- Generating function for the diagrams with a fixed Durfee rectangle. -/
theorem hasSum_fixedDurfeeRectangle {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    HasSum (fun D : {D : YoungDiagram // durfeeRectangleHeight D k = n} => q ^ D.1.card)
      (q ^ (n * (n + k)) / (qPochhammer q n * qPochhammer q (n + k))) := by
  have h₁ := hasSum_boundedWidthDiagram hq0 hq1 n
  have h₂ := hasSum_boundedWidthDiagram hq0 hq1 (n + k)
  have hsum := summable_mul_of_summable_norm
    (f := fun D : BoundedWidthDiagram n => q ^ D.1.card)
    (g := fun D : BoundedWidthDiagram (n + k) => q ^ D.1.card)
    (by simpa only [norm_pow, Real.norm_eq_abs, abs_of_pos hq0] using h₁.summable)
    (by simpa only [norm_pow, Real.norm_eq_abs, abs_of_pos hq0] using h₂.summable)
  have h := (h₁.mul h₂ hsum).mul_left (q ^ (n * (n + k)))
  rw [← mul_inv, ← div_eq_mul_inv] at h
  apply ((durfeeRectangleEquiv k n).hasSum_iff.mpr h).congr_fun
  intro D
  simp only [Function.comp_apply, durfeeRectangleEquiv_card D, pow_add, mul_assoc]

/-- Side length of the largest upper-left square in the Ferrers diagram. -/
def durfeeSide {m : ℕ} (p : Nat.Partition m) : ℕ :=
  durfeeRectangleHeight (ofPartition p) 0

/-- The square of side `n` fits and the square of side `n + 1` does not. -/
theorem durfeeSide_eq_iff {m n : ℕ} {p : Nat.Partition m} :
    durfeeSide p = n ↔ (n, n) ∉ ofPartition p ∧
      ∀ i j, i < n → j < n → (i, j) ∈ ofPartition p := by
  simpa [durfeeSide] using (height_eq_iff (D := ofPartition p) (k := 0) (n := n))

open scoped Classical in
/-- Generating function of partitions with a fixed Durfee square side, grouped by weight. -/
theorem hasSum_card_partition_durfeeSide {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun m : ℕ => (Fintype.card {p : Nat.Partition m // durfeeSide p = n} : ℝ) * q ^ m)
      (q ^ (n ^ 2) / qPochhammer q n ^ 2) := by
  let pack : (Σ m, {p : Nat.Partition m // durfeeSide p = n}) ≃
      {p : (Σ m, Nat.Partition m) // durfeeSide p.2 = n} :=
    ⟨fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  let e := (diagramEquivPartition.subtypeEquiv (q := fun p => durfeeSide p.2 = n)
    (p := fun D => durfeeRectangleHeight D 0 = n) (fun D => by
      change _ ↔ durfeeRectangleHeight (ofPartition (D.toPartition rfl)) 0 = n
      rw [ofPartition_toPartition])).trans pack.symm
  have h := hasSum_fixedDurfeeRectangle hq0 hq1 0 n
  rw [Nat.add_zero, ← pow_two, ← pow_two] at h
  have hs : HasSum (fun p : Σ m, {p : Nat.Partition m // durfeeSide p = n} => q ^ p.1)
      (q ^ (n ^ 2) / qPochhammer q n ^ 2) := e.hasSum_iff.mp h
  apply hs.sigma
  intro m
  simpa using (hasSum_fintype (fun _ : {p : Nat.Partition m // durfeeSide p = n} => q ^ m))

private theorem summable_diagramWeights {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun D : YoungDiagram => q ^ D.card) := by
  have hq : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  simpa only [Function.comp_def, diagramEquivPartition, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hq0, Equiv.coe_fn_mk] using
      diagramEquivPartition.summable_iff.mpr (summable_partitionWeights hq)

private theorem hasSum_rectangleTerm_to_diagramSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    HasSum (fun n => q ^ (n * (n + k)) / (qPochhammer q n * qPochhammer q (n + k)))
      (∑' D : YoungDiagram, q ^ D.card) := by
  let e := Equiv.sigmaFiberEquiv (fun D : YoungDiagram => durfeeRectangleHeight D k)
  have hs : HasSum (fun p : Σ n, {D : YoungDiagram // durfeeRectangleHeight D k = n} =>
      q ^ p.2.val.card) (∑' D : YoungDiagram, q ^ D.card) :=
    e.hasSum_iff.mpr (summable_diagramWeights hq0 hq1).hasSum
  exact hs.sigma (hasSum_fixedDurfeeRectangle hq0 hq1 k)

private theorem diagramSum_eq_durfeeSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' D : YoungDiagram, q ^ D.card) = durfeeSeries q := by
  have h := hasSum_rectangleTerm_to_diagramSum hq0 hq1 0
  have h' : HasSum (fun n => q ^ (n ^ 2) / qPochhammer q n ^ 2)
      (∑' D : YoungDiagram, q ^ D.card) := by simpa only [Nat.add_zero, pow_two] using h
  exact h'.unique (summable_durfeeSeries_real hq0 hq1).hasSum

/-- The partition series proved by the square decomposition, without using the infinite product
identity for `P`. -/
theorem hasSum_card_partition_real_of_durfeeSquare {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => (Fintype.card (Nat.Partition m) : ℝ) * q ^ m) (durfeeSeries q) := by
  have hd : HasSum (fun D : YoungDiagram => q ^ D.card) (durfeeSeries q) := by
    rw [← diagramSum_eq_durfeeSeries hq0 hq1]
    exact (summable_diagramWeights hq0 hq1).hasSum
  have hp : HasSum (fun p : Σ m, Nat.Partition m => q ^ p.1) (durfeeSeries q) := by
    refine HasSum.congr_fun (g := fun p : Σ m, Nat.Partition m => q ^ p.1)
      (diagramEquivPartition.symm.hasSum_iff.mpr hd) ?_
    rintro ⟨m, p⟩
    change q ^ m = q ^ (ofPartition p).card
    rw [card_ofPartition]
  refine hp.sigma (g := fun m => (Fintype.card (Nat.Partition m) : ℝ) * q ^ m) ?_
  intro m
  simpa using (hasSum_fintype (fun _ : Nat.Partition m => q ^ m))

/-- Combinatorial proof of the rectangle identity: the same partition series is obtained by
choosing the largest rectangle of each offset `k`. -/
theorem hasSum_rectangleTerm_of_durfeeRectangle {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    HasSum (fun n => q ^ (n * (n + k)) / (qPochhammer q n * qPochhammer q (n + k)))
      (durfeeSeries q) := by
  rw [← diagramSum_eq_durfeeSeries hq0 hq1]
  exact hasSum_rectangleTerm_to_diagramSum hq0 hq1 k

end EulerianModularity
