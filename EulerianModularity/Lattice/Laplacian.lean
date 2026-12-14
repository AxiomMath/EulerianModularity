/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Lattice.Determinant

/-!
# The twisted discrete Laplacian

Functions `φ : ℤ² → ℂ` with `φ(x+N, y) = X φ(x,y)` and `φ(x, y+M) = Y φ(x,y)` form a space of
dimension `NM`; the discrete Laplacian `Δφ(p) = 4φ(p) - ∑_{neighbours} φ` preserves it, and its
determinant there is `D_{N,M}(X,Y)` [Section 4.1]: the functions `u^x v^y` with `u^N = X`,
`v^M = Y` form a basis of eigenfunctions with eigenvalues `4 - u - u⁻¹ - v - v⁻¹`.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

/-- Functions on `ℤ²` with twists `X` and `Y` along periods `N` and `M` [Section 4.1]. -/
def twistedFunctions (N M : ℕ) (X Y : ℂ) : Submodule ℂ (ℤ × ℤ → ℂ) where
  carrier := {φ | ∀ x y : ℤ, φ (x + N, y) = X * φ (x, y) ∧ φ (x, y + M) = Y * φ (x, y)}
  add_mem' := by
    intro φ ψ hφ hψ x y
    simp only [Pi.add_apply]
    constructor
    · rw [(hφ x y).1, (hψ x y).1]; ring
    · rw [(hφ x y).2, (hψ x y).2]; ring
  zero_mem' := by simp
  smul_mem' := by
    intro c φ hφ x y
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [(hφ x y).1]; ring
    · rw [(hφ x y).2]; ring

/-- The discrete Laplacian: four times the value at a vertex minus the values at its four
neighbours [Section 4.1]. -/
def discreteLaplacian : (ℤ × ℤ → ℂ) →ₗ[ℂ] (ℤ × ℤ → ℂ) where
  toFun φ p := 4 * φ p - φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2) - φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1)
  map_add' φ ψ := by ext p; simp only [Pi.add_apply]; ring
  map_smul' c φ := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem discreteLaplacian_apply (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    discreteLaplacian φ p =
      4 * φ p - φ (p.1 + 1, p.2) - φ (p.1 - 1, p.2) - φ (p.1, p.2 + 1) - φ (p.1, p.2 - 1) :=
  (rfl)

/-- The Laplacian preserves the twisted boundary conditions. -/
theorem discreteLaplacian_mem_twistedFunctions {N M : ℕ} {X Y : ℂ} {φ : ℤ × ℤ → ℂ}
    (hφ : φ ∈ twistedFunctions N M X Y) : discreteLaplacian φ ∈ twistedFunctions N M X Y := by
  change ∀ x y : ℤ, φ (x + N, y) = X * φ (x, y) ∧ φ (x, y + M) = Y * φ (x, y) at hφ
  intro x y
  simp only [discreteLaplacian_apply]
  constructor
  · rw [show x + N + 1 = x + 1 + N by ring, show x + N - 1 = x - 1 + N by ring,
      (hφ x y).1, (hφ (x + 1) y).1, (hφ (x - 1) y).1, (hφ x (y + 1)).1, (hφ x (y - 1)).1]
    ring
  · rw [show y + M + 1 = y + 1 + M by ring, show y + M - 1 = y - 1 + M by ring,
      (hφ x y).2, (hφ (x + 1) y).2, (hφ (x - 1) y).2, (hφ x (y + 1)).2, (hφ x (y - 1)).2]
    ring

/-- The discrete Laplacian acting on twisted functions. -/
def twistedLaplacian (N M : ℕ) (X Y : ℂ) :
    twistedFunctions N M X Y →ₗ[ℂ] twistedFunctions N M X Y :=
  discreteLaplacian.restrict fun _ hφ => discreteLaplacian_mem_twistedFunctions hφ

private theorem twist_iterate {f : ℤ → ℂ} {n : ℤ} {u : ℂ} (hu : u ≠ 0)
    (hf : ∀ x, f (x + n) = u * f x) (x k : ℤ) : f (x + k * n) = u ^ k * f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [show x + ((k : ℤ) + 1) * n = x + (k : ℤ) * n + n by ring, hf, ih,
        zpow_add₀ hu, zpow_one]
      ring
  | pred k ih =>
      apply (mul_right_inj' hu).mp
      rw [← hf, show x + (-(k : ℤ) - 1) * n + n = x + (-(k : ℤ)) * n by ring, ih,
        sub_eq_add_neg, zpow_add₀ hu, zpow_neg_one]
      calc
        u ^ (-(k : ℤ)) * f x = u ^ (-(k : ℤ)) * (u * u⁻¹) * f x := by rw [mul_inv_cancel₀ hu,
            mul_one]
        _ = _ := by ring

private def boxResidue {n : ℕ} (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by have := Int.emod_lt_of_pos x (by exact_mod_cast hn : 0 < (n : ℤ)); omega⟩

private theorem cast_boxResidue {n : ℕ} (hn : 0 < n) (x : ℤ) :
    ((boxResidue hn x).val : ℤ) = x % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))

private theorem boxResidue_add_period {n : ℕ} (hn : 0 < n) (x : ℤ) :
    boxResidue hn (x + n) = boxResidue hn x := by
  apply Fin.ext
  simp [boxResidue, Int.add_emod_right]

private theorem boxResidue_cast {n : ℕ} (hn : 0 < n) (x : Fin n) :
    boxResidue hn (x.val : ℤ) = x := by
  apply Fin.ext
  simp [boxResidue, Int.emod_eq_of_lt (by omega) (by omega : (x.val : ℤ) < n)]

/-- Restriction to the fundamental box; extension uses the two integer quotients as twist powers. -/
def twistedFunctionsEquivBox {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {X Y : ℂ}
    (hX : X ≠ 0) (hY : Y ≠ 0) : twistedFunctions N M X Y ≃ₗ[ℂ] (Fin N × Fin M → ℂ) := by
  let restrict : twistedFunctions N M X Y →ₗ[ℂ] (Fin N × Fin M → ℂ) :=
    { toFun := fun φ p => φ.val (p.1.val, p.2.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective restrict ⟨?_, ?_⟩
  · intro φ ψ h
    apply Subtype.ext
    funext ⟨x, y⟩
    have reconstruct (f : twistedFunctions N M X Y) :
        f.val (x, y) = X ^ (x / N : ℤ) * (Y ^ (y / M : ℤ) *
          restrict f (boxResidue hN x, boxResidue hM y)) := by
      have hf : ∀ i j : ℤ, f.val (i + N, j) = X * f.val (i, j) ∧
          f.val (i, j + M) = Y * f.val (i, j) := f.property
      have h₁ := twist_iterate (f := fun i => f.val (i, y)) hX (fun i => (hf i y).1) (x % N) (x / N)
      have h₂ := twist_iterate (f := fun j => f.val (x % N, j)) hY (fun j => (hf (x % N) j).2)
        (y % M) (y / M)
      rw [show x % N + x / N * N = x by simpa only [mul_comm] using Int.emod_add_mul_ediv x N] at h₁
      rw [show y % M + y / M * M = y by simpa only [mul_comm] using Int.emod_add_mul_ediv y M] at h₂
      rw [h₁, h₂]
      change _ = X ^ (x / N : ℤ) * (Y ^ (y / M : ℤ) *
        f.val (((boxResidue hN x).val : ℤ), ((boxResidue hM y).val : ℤ)))
      rw [cast_boxResidue, cast_boxResidue]
    rw [reconstruct φ, reconstruct ψ, h]
  · intro g
    let φ (p : ℤ × ℤ) := X ^ (p.1 / N : ℤ) * (Y ^ (p.2 / M : ℤ) *
      g (boxResidue hN p.1, boxResidue hM p.2))
    have hφ : φ ∈ twistedFunctions N M X Y := by
      intro x y
      have hdiv (n : ℕ) (hn : 0 < n) (i : ℤ) : (i + n) / (n : ℤ) = i / n + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by exact_mod_cast hn.ne')]
      constructor
      · simp only [φ, hdiv N hN, boxResidue_add_period, zpow_add₀ hX, zpow_one]
        ring
      · simp only [φ, hdiv M hM, boxResidue_add_period, zpow_add₀ hY, zpow_one]
        ring
    refine ⟨⟨φ, hφ⟩, ?_⟩
    funext ⟨x, y⟩
    change φ (x.val, y.val) = g (x, y)
    simp [φ, Int.ediv_eq_zero_of_lt (by omega) (by omega : (x.val : ℤ) < N),
      Int.ediv_eq_zero_of_lt (by omega) (by omega : (y.val : ℤ) < M), boxResidue_cast]

theorem finrank_twistedFunctions {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {X Y : ℂ} (hX : X ≠ 0)
    (hY : Y ≠ 0) : Module.finrank ℂ (twistedFunctions N M X Y) = N * M := by
  rw [(twistedFunctionsEquivBox hN hM hX hY).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private theorem twist_root_ne_zero {u X : ℂ} {n : ℕ} (hn : 0 < n) (hX : X ≠ 0)
    (hu : u ^ n = X) : u ≠ 0 := by
  rintro rfl
  exact hX (hu.symm.trans (zero_pow hn.ne'))

/-- The plane wave for a pair of roots of the twists. -/
private def planeWave {N M : ℕ} {X Y u v : ℂ} (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hu : u ^ N = X) (hv : v ^ M = Y) : twistedFunctions N M X Y :=
  ⟨fun p => u ^ p.1 * v ^ p.2, by
    intro x y
    constructor
    · simp only [zpow_add₀ hu₀, zpow_natCast, hu]
      ring
    · simp only [zpow_add₀ hv₀, zpow_natCast, hv]
      ring⟩

private theorem twistedLaplacian_planeWave {N M : ℕ} {X Y u v : ℂ}
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (hu : u ^ N = X) (hv : v ^ M = Y) :
    twistedLaplacian N M X Y (planeWave hu₀ hv₀ hu hv) =
      (4 - u - u⁻¹ - v - v⁻¹) • planeWave hu₀ hv₀ hu hv := by
  apply Subtype.ext
  funext ⟨x, y⟩
  change discreteLaplacian (fun p => u ^ p.1 * v ^ p.2) (x, y) =
    (4 - u - u⁻¹ - v - v⁻¹) * (u ^ x * v ^ y)
  simp only [discreteLaplacian_apply, sub_eq_add_neg, zpow_add₀ hu₀, zpow_add₀ hv₀,
    zpow_one, zpow_neg_one]
  ring

private theorem sum_root_ratio_pow {n : ℕ} {u v X : ℂ} (hv₀ : v ≠ 0)
    (hu : u ^ n = X) (hv : v ^ n = X) :
    (∑ j : Fin n, (u / v) ^ j.val) = if u = v then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, div_self hv₀]
  · apply (mul_left_inj' (sub_ne_zero.mpr (by
      intro h'; exact h ((div_eq_iff hv₀).mp h' |>.trans (one_mul _))))).mp
    rw [Fin.sum_univ_eq_sum_range (fun j => (u / v) ^ j), geom_sum_mul, div_pow, hu, hv,
      div_self (pow_ne_zero n hv₀ |> fun h' => hv ▸ h'), sub_self, zero_mul]

private theorem planeWave_pairing {N M : ℕ} {u₁ u₂ v₁ v₂ X Y : ℂ} (hu₂₀ : u₂ ≠ 0) (hv₂₀ : v₂ ≠ 0)
    (hu₁ : u₁ ^ N = X) (hu₂ : u₂ ^ N = X) (hv₁ : v₁ ^ M = Y) (hv₂ : v₂ ^ M = Y) :
    (∑ p : Fin N × Fin M, (u₁ ^ p.1.val * v₁ ^ p.2.val) / (u₂ ^ p.1.val * v₂ ^ p.2.val)) =
      if u₁ = u₂ ∧ v₁ = v₂ then (N : ℂ) * M else 0 := by
  simp only [← Finset.univ_product_univ, Finset.sum_product, mul_div_mul_comm, ← div_pow,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_root_ratio_pow hu₂₀ hu₁ hu₂,
    sum_root_ratio_pow hv₂₀ hv₁ hv₂]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;> simp [hu, hv]

private theorem nthRoots_toFinset_val {n : ℕ} (hn : 0 < n) {X : ℂ} (hX : X ≠ 0) :
    (Polynomial.nthRoots n X).toFinset.val = Polynomial.nthRoots n X := by
  classical
  rw [Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup hX)]

private theorem nthRoots_toFinset_card {n : ℕ} (hn : 0 < n) {X : ℂ} (hX : X ≠ 0) :
    (Polynomial.nthRoots n X).toFinset.card = n := by
  classical
  rw [← Finset.card_val, nthRoots_toFinset_val hn hX]
  unfold Polynomial.nthRoots
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C]

/-- The determinant of the twisted Laplacian is the product `D_{N,M}(X,Y)` of its eigenvalues
[(4.2)]. -/
theorem det_twistedLaplacian {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {X Y : ℂ} (hX : ‖X‖ = 1)
    (hY : ‖Y‖ = 1) : LinearMap.det (twistedLaplacian N M X Y) = latticeDet N M X Y := by
  classical
  have hX₀ : X ≠ 0 := norm_ne_zero_iff.mp (by rw [hX]; norm_num)
  have hY₀ : Y ≠ 0 := norm_ne_zero_iff.mp (by rw [hY]; norm_num)
  let S := (Polynomial.nthRoots N X).toFinset
  let T := (Polynomial.nthRoots M Y).toFinset
  let U := S ×ˢ T
  have uRoot (i : U) : i.val.1 ^ N = X := (Polynomial.mem_nthRoots hN).mp
    (Multiset.mem_toFinset.mp (Finset.mem_product.mp i.property).1)
  have vRoot (i : U) : i.val.2 ^ M = Y := (Polynomial.mem_nthRoots hM).mp
    (Multiset.mem_toFinset.mp (Finset.mem_product.mp i.property).2)
  have u₀ (i : U) : i.val.1 ≠ 0 := twist_root_ne_zero hN hX₀ (uRoot i)
  have v₀ (i : U) : i.val.2 ≠ 0 := twist_root_ne_zero hM hY₀ (vRoot i)
  let f (i : U) := planeWave (u₀ i) (v₀ i) (uRoot i) (vRoot i)
  -- Pair a vanishing linear combination with the inverse wave on the fundamental box.
  have hf : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let pairing : twistedFunctions N M X Y →ₗ[ℂ] ℂ :=
      { toFun := fun φ => ∑ p : Fin N × Fin M,
          φ.val (p.1.val, p.2.val) / (i.val.1 ^ p.1.val * i.val.2 ^ p.2.val)
        map_add' := fun φ ψ => by simp only [Submodule.coe_add, Pi.add_apply, add_div,
            Finset.sum_add_distrib]
        map_smul' := fun a φ => by
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_div_assoc,
            Finset.mul_sum] }
    have hpair (j : U) : pairing (f j) = if j = i then (N : ℂ) * M else 0 := by
      change (∑ p : Fin N × Fin M,
        (j.val.1 ^ (p.1.val : ℤ) * j.val.2 ^ (p.2.val : ℤ)) /
          (i.val.1 ^ p.1.val * i.val.2 ^ p.2.val)) = _
      simp only [zpow_natCast]
      rw [planeWave_pairing (u₀ i) (v₀ i) (uRoot j) (uRoot i) (vRoot j) (vRoot i)]
      by_cases h : j = i
      · simp [h]
      · have h' : ¬ (j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
          fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2))
        simp [h, h']
    have hh := congrArg pairing hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hpair, mul_ite, mul_zero] at hh
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right hj) (by simp), ite_eq_left rfl] at hh
    exact (mul_eq_zero.mp hh).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hM.ne'))
  let e := twistedFunctionsEquivBox hN hM hX₀ hY₀
  let _ : FiniteDimensional ℂ (twistedFunctions N M X Y) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have hc : Fintype.card U = Module.finrank ℂ (twistedFunctions N M X Y) := by
    rw [Fintype.card_coe, Finset.card_product, nthRoots_toFinset_card hN hX₀,
      nthRoots_toFinset_card hM hY₀, finrank_twistedFunctions hN hM hX₀ hY₀]
  let B := basisOfLinearIndependentOfCardEqFinrank' f hf hc
  have hB (i : U) : B i = f i := by simp [B]
  let eigenvalue (p : ℂ × ℂ) := 4 - p.1 - p.1⁻¹ - p.2 - p.2⁻¹
  have hdiag : LinearMap.toMatrix B B (twistedLaplacian N M X Y) =
      Matrix.diagonal (eigenvalue ∘ Subtype.val) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hB j]
    rw [show twistedLaplacian N M X Y (f j) = eigenvalue j.val • f j from
      twistedLaplacian_planeWave _ _ _ _, ← hB j]
    by_cases h : i = j <;> simp [h]
  rw [← LinearMap.det_toMatrix B, hdiag, Matrix.det_diagonal]
  change (∏ i : U, eigenvalue i.val) = _
  rw [← Finset.prod_subtype U (fun _ => Iff.rfl) eigenvalue]
  unfold latticeDet
  change (U.val.map eigenvalue).prod = _
  rw [Finset.product_val, nthRoots_toFinset_val hN hX₀, nthRoots_toFinset_val hM hY₀]

end EulerianModularity
