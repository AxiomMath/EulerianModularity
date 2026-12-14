/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Lattice.Profile
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The lattice determinant `D_{N,M}(X, Y)`

`D_{N,M}(X,Y) = ∏_{u^N = X} ∏_{v^M = Y} (4 - u - u⁻¹ - v - v⁻¹)` [(4.2)], the product of the
eigenvalues of the discrete Laplacian on an `N`-by-`M` torus with twists `X` and `Y` (see
`EulerianModularity.Lattice.Laplacian`). We prove the symmetry
`D_{N,M}(X,Y) = D_{M,N}(Y,X)` [(4.3)] and the factorization by rows [Lemma 4.1, (4.5)].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex

/-- The lattice determinant `D_{N,M}(X,Y) = ∏_{u^N = X} ∏_{v^M = Y} (4 - u - u⁻¹ - v - v⁻¹)`
[(4.2)], where the roots are counted with multiplicity as `Polynomial.nthRoots`. -/
@[expose] def latticeDet (N M : ℕ) (X Y : ℂ) : ℂ :=
  (((Polynomial.nthRoots N X) ×ˢ (Polynomial.nthRoots M Y)).map
    fun p : ℂ × ℂ => 4 - p.1 - p.1⁻¹ - p.2 - p.2⁻¹).prod

/-- The symmetry (4.3): exchanging the two lattice directions permutes the factors. -/
theorem latticeDet_swap (N M : ℕ) (X Y : ℂ) : latticeDet N M X Y = latticeDet M N Y X := by
  unfold latticeDet
  rw [← Multiset.map_swap_product (Polynomial.nthRoots N X) (Polynomial.nthRoots M Y),
    Multiset.map_map]
  congr 1
  congr 1
  funext p
  change 4 - p.1 - p.1⁻¹ - p.2 - p.2⁻¹ = 4 - p.2 - p.2⁻¹ - p.1 - p.1⁻¹
  ring

open Polynomial in
private theorem nthRoots_exp_eq_map {n : ℕ} (hn : 0 < n) (a : ℝ) :
    nthRoots n (cexp (2 * π * I * a)) = (Multiset.range n).map
      (fun j : ℕ => cexp (2 * π * I * ((j + (a : ℂ)) / n))) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha : cexp (2 * π * I * a / n) ^ n = cexp (2 * π * I * a) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
  rw [(Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_eq ha]
  apply congrArg (fun f : ℕ → ℂ => (Multiset.range n).map f)
  funext j
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

private theorem norm_phase (a : ℝ) : ‖cexp (2 * π * I * a)‖ = 1 := by
  rw [show 2 * (π : ℂ) * I * a = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem prod_one_sub_mul_nthRoots {n : ℕ} (hn : 0 < n) (a : ℝ) {z : ℂ}
    (hz : z ≠ 0) :
    ((Polynomial.nthRoots n (cexp (2 * π * I * a))).map (fun v => 1 - v * z)).prod =
      1 - cexp (2 * π * I * a) * z ^ n := by
  let Y : ℂ := cexp (2 * π * I * a)
  let S := Polynomial.nthRoots n Y
  have hc : S.card = n := by simp [S, Y, nthRoots_exp_eq_map hn a]
  have hfac : (S.map (fun v => z⁻¹ - v)).prod = (z⁻¹) ^ n - Y := by
    have hp : (Polynomial.X ^ n - Polynomial.C Y).Monic := Polynomial.monic_X_pow_sub_C Y hn.ne'
    have h := (IsAlgClosed.splits
        (Polynomial.X ^ n - Polynomial.C Y)).eval_eq_prod_roots_of_monic hp z⁻¹
    simpa [S, Polynomial.nthRoots] using h.symm
  have he : ∀ v : ℂ, 1 - v * z = z * (z⁻¹ - v) := by
    intro v
    rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z v]
  change (S.map (fun v => 1 - v * z)).prod = 1 - Y * z ^ n
  simp only [he, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc, hfac]
  rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_comm (z ^ n)]

private theorem prod_lattice_row {M : ℕ} (hM : 0 < M) (b s : ℝ) :
    ((Polynomial.nthRoots M (cexp (2 * π * I * b))).map
      (fun v => ((2 * Real.cosh s : ℝ) : ℂ) - v - v⁻¹)).prod =
        ((Real.exp (M * s) : ℝ) : ℂ) *
          ((‖1 - cexp (2 * π * I * b) * (Real.exp (-(M * s)) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  let S := Polynomial.nthRoots M (cexp (2 * π * I * b))
  let z : ℂ := Real.exp (-s)
  let w : ℂ := Real.exp s
  have hz : z ≠ 0 := by
    dsimp [z]
    exact_mod_cast (Real.exp_ne_zero (-s))
  have hwz : w * z = 1 := by
    dsimp [w, z]
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hc : S.card = M := by simp [S, nthRoots_exp_eq_map hM b]
  have hnorm (v : ℂ) (hv : v ∈ S) : ‖v‖ = 1 := by
    have hpow := (Polynomial.mem_nthRoots hM).mp hv
    have h := congrArg norm hpow
    rw [norm_pow, norm_phase, ← one_pow M] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hM.ne').mp h
  have he (v : ℂ) (hv : v ∈ S) :
      ((2 * Real.cosh s : ℝ) : ℂ) - v - v⁻¹ =
        w * (1 - v * z) * (starRingEnd ℂ) (1 - v * z) := by
    have hvi : v * v⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm v hv]; norm_num))
    have hcosh : ((2 * Real.cosh s : ℝ) : ℂ) = w + z := by
      dsimp [w, z]
      rw [Real.cosh_eq]
      push_cast
      ring
    rw [hcosh, map_sub, map_one, map_mul, ← Complex.inv_eq_conj (hnorm v hv)]
    have hzconj : (starRingEnd ℂ) z = z := Complex.conj_ofReal _
    rw [hzconj]
    calc
      w + z - v - v⁻¹ = w - v * (w * z) - v⁻¹ * (w * z) + v * v⁻¹ * (w * z) * z := by
        rw [hwz, hvi]; ring
      _ = _ := by ring
  change (S.map _).prod = _
  rw [Multiset.map_congr rfl he, Multiset.prod_map_mul, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, hc]
  have hstar : (S.map (fun v => (starRingEnd ℂ) (1 - v * z))).prod =
      (starRingEnd ℂ) ((S.map (fun v => 1 - v * z)).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [hstar, prod_one_sub_mul_nthRoots hM b hz, mul_assoc, Complex.mul_conj, ← Complex.sq_norm]
  have hp (x : ℝ) : ((Real.exp x : ℝ) : ℂ) ^ M = (Real.exp (M * x) : ℝ) := by
    exact_mod_cast (Real.exp_nat_mul x M).symm
  rw [show w ^ M = ((Real.exp (M * s) : ℝ) : ℂ) from hp s,
    show z ^ M = ((Real.exp (-(M * s)) : ℝ) : ℂ) by rw [show z ^ M = _ from hp (-s), mul_neg]]

private theorem prod_multiset_rows (S T : Multiset ℂ) (f : ℂ × ℂ → ℂ) :
    ((S ×ˢ T).map f).prod = (S.map (fun u => (T.map (fun v => f (u, v))).prod)).prod := by
  induction S using Multiset.induction with
  | empty => simp
  | cons u S ih => simp only [Multiset.cons_product, Multiset.map_add, Multiset.prod_add,
      Multiset.map_map, Function.comp_apply, Multiset.map_cons, Multiset.prod_cons, ih]

private theorem four_sub_phase (x : ℝ) :
    4 - cexp (2 * π * I * x) - (cexp (2 * π * I * x))⁻¹ =
      ((2 * Real.cosh (latticeProfile x) : ℝ) : ℂ) := by
  rw [two_mul_cosh_latticeProfile, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos]
  have h : (2 : ℂ) * π * I * x = (2 * π * x) * I := by ring
  rw [h, neg_mul]
  ring

/-- **Lemma 4.1** (factorization by rows). With `X = e^{2πia}`, `Y = e^{2πib}` and
`s_j = f((j+a)/N)`,
`D_{N,M}(X,Y) = exp(M ∑_{j<N} s_j) ∏_{j<N} |1 - Y e^{-M s_j}|²` [(4.5)]. -/
theorem latticeDet_eq_rows {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (a b : ℝ) :
    latticeDet N M (cexp (2 * π * I * a)) (cexp (2 * π * I * b)) =
      ((Real.exp (M * ∑ j ∈ Finset.range N, latticeProfile ((j + a) / N)) *
        ∏ j ∈ Finset.range N,
          ‖1 - cexp (2 * π * I * b) * (Real.exp (-(M * latticeProfile ((j + a) / N))) : ℂ)‖ ^ 2
          : ℝ) : ℂ) := by
  let S := Polynomial.nthRoots M (cexp (2 * π * I * b))
  let s (j : ℕ) := latticeProfile ((j + a) / N)
  let A (j : ℕ) := Real.exp (M * s j)
  let B (j : ℕ) := ‖1 - cexp (2 * π * I * b) * (Real.exp (-(M * s j)) : ℂ)‖ ^ 2
  unfold latticeDet
  rw [prod_multiset_rows, nthRoots_exp_eq_map hN a, Multiset.map_map]
  have hrow (j : ℕ) :
      (S.map (fun v => 4 - cexp (2 * π * I * ((j + (a : ℂ)) / N)) -
        (cexp (2 * π * I * ((j + (a : ℂ)) / N)))⁻¹ - v - v⁻¹)).prod =
        ((A j * B j : ℝ) : ℂ) := by
    have h := four_sub_phase ((j + a) / N)
    push_cast at h
    simp only [h, A, B, Complex.ofReal_mul]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh, s] using
      prod_lattice_row hM b (s j)
  change ((Multiset.range N).map (fun j => (S.map _).prod)).prod = _
  simp only [hrow]
  change ((∏ j ∈ Finset.range N, ((A j * B j : ℝ) : ℂ))) = _
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib]
  have hA : (∏ j ∈ Finset.range N, A j) = Real.exp (M * ∑ j ∈ Finset.range N, s j) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hA]

end EulerianModularity
