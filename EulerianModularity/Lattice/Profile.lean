/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The row profile `f(x) = 2 arsinh(sin πx)`

The function `f(x) = 2 arsinh(sin πx)` [(4.4)] satisfies `2 cosh f(x) = 4 - 2 cos(2πx)`, which is
how the rows of the lattice determinant are evaluated [Section 4.2]. We record its elementary
properties and its integral `I = ∫₀¹ f` [Section 5], and the second Bernoulli polynomial
`B₂(a) = a² - a + 1/6` [Section 3.3].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

/-- The second Bernoulli polynomial `B₂(a) = a² - a + 1/6`, as Mathlib's `Polynomial.bernoulli 2`
evaluated at a real number. -/
@[expose] def bernoulliTwo (a : ℝ) : ℝ := ((Polynomial.bernoulli 2).map (algebraMap ℚ ℝ)).eval a

theorem bernoulliTwo_eq (a : ℝ) : bernoulliTwo a = a ^ 2 - a + 1 / 6 := by
  rw [bernoulliTwo, Polynomial.eval_map, Polynomial.bernoulli_def]
  norm_num [Finset.sum_range_succ, bernoulli_two, bernoulli_one, bernoulli_zero,
    Polynomial.eval₂_monomial]
  ring

/-- The row profile `f(x) = 2 arsinh(sin πx)` [(4.4)]. -/
@[expose] def latticeProfile (x : ℝ) : ℝ := 2 * Real.arsinh (Real.sin (Real.pi * x))

/-- The area constant `I = ∫₀¹ f(x) dx` [Section 5]. -/
@[expose] def profileIntegral : ℝ := ∫ x in (0 : ℝ)..1, latticeProfile x

/-- `4 - 2 cos(2πx) = 2 cosh f(x)` [Section 4.2]. -/
theorem two_mul_cosh_latticeProfile (x : ℝ) :
    2 * Real.cosh (latticeProfile x) = 4 - 2 * Real.cos (2 * Real.pi * x) := by
  rw [latticeProfile, mul_assoc, Real.cosh_two_mul, Real.cos_two_mul_eq_one_sub]
  have h := Real.cosh_sq_sub_sinh_sq (Real.arsinh (Real.sin (Real.pi * x)))
  rw [Real.sinh_arsinh] at h ⊢
  linarith

theorem latticeProfile_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ latticeProfile x := by
  rw [latticeProfile]
  apply mul_nonneg (by norm_num)
  rw [← Real.arsinh_zero, Real.arsinh_le_arsinh]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (by simpa using mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le)

@[simp] theorem latticeProfile_zero : latticeProfile 0 = 0 := by
  simp [latticeProfile]

@[simp] theorem latticeProfile_one : latticeProfile 1 = 0 := by
  simp [latticeProfile]

theorem latticeProfile_one_sub (x : ℝ) : latticeProfile (1 - x) = latticeProfile x := by
  simp [latticeProfile, mul_sub, Real.sin_pi_sub]

theorem contDiff_latticeProfile : ContDiff ℝ (⊤ : ℕ∞) latticeProfile := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.pi * x) :=
    contDiff_const.mul contDiff_id
  exact contDiff_const.mul (Real.contDiff_arsinh.comp (Real.contDiff_sin.comp h))

/-- `f'(x) = 2π cos(πx) / √(1 + sin²(πx))` [proof of Lemma 5.1]. -/
theorem deriv_latticeProfile (x : ℝ) :
    deriv latticeProfile x =
      2 * Real.pi * Real.cos (Real.pi * x) / Real.sqrt (1 + Real.sin (Real.pi * x) ^ 2) := by
  have h₁ : HasDerivAt (fun y => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h₂ := (Real.hasDerivAt_sin (Real.pi * x)).comp x h₁
  have h := ((Real.hasDerivAt_arsinh (Real.sin (Real.pi * x))).comp x h₂).const_mul 2
  calc
    deriv latticeProfile x =
        2 * ((Real.sqrt (1 + Real.sin (Real.pi * x) ^ 2))⁻¹ *
          (Real.cos (Real.pi * x) * Real.pi)) := h.deriv
    _ = _ := by rw [div_eq_mul_inv]; ring

end EulerianModularity
