/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The three Eulerian series

This file defines the `q`-Pochhammer symbol `(q)_n = ∏_{j=1}^n (1 - q^j)`, the Durfee square
series `P(q)`, the two Rogers–Ramanujan series `G(q)` and `H(q)`, and their normalizations
`E(τ) = q^{-1/24} P(q)`, `g(τ) = q^{-1/60} G(q)` and `h(τ) = q^{11/60} H(q)` with
`q = e^{2πiτ}`.

The series are defined for every `q` in an `RCLike` field, as `tsum`s; they converge for
`‖q‖ < 1` (see `EulerianModularity.QSeries.Pochhammer`).
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex

/-- The `q`-Pochhammer symbol `(q)_n = ∏_{j=1}^{n} (1 - q^j)`; the empty product is `1`. -/
@[expose] def qPochhammer {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

/-- The Durfee square series `P(q) = ∑_{n ≥ 0} q^{n²} / (q)_n²`. -/
@[expose] def durfeeSeries {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer q n ^ 2

/-- The first Rogers–Ramanujan series `G(q) = ∑_{n ≥ 0} q^{n²} / (q)_n`. -/
@[expose] def rogersRamanujanG {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer q n

/-- The second Rogers–Ramanujan series `H(q) = ∑_{n ≥ 0} q^{n² + n} / (q)_n`. -/
@[expose] def rogersRamanujanH {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer q n

/-- `E(τ) = q^{-1/24} P(q)` with `q = e^{2πiτ}`, where `q^{-1/24} = e^{-2πiτ/24}`. -/
@[expose] def durfeeE (τ : ℂ) : ℂ :=
  cexp (-(2 * π * I * τ) / 24) * durfeeSeries (cexp (2 * π * I * τ))

/-- `g(τ) = q^{-1/60} G(q)` with `q = e^{2πiτ}`. -/
@[expose] def normalizedG (τ : ℂ) : ℂ :=
  cexp (-(2 * π * I * τ) / 60) * rogersRamanujanG (cexp (2 * π * I * τ))

/-- `h(τ) = q^{11/60} H(q)` with `q = e^{2πiτ}`. -/
@[expose] def normalizedH (τ : ℂ) : ℂ :=
  cexp (11 * (2 * π * I * τ) / 60) * rogersRamanujanH (cexp (2 * π * I * τ))

@[simp] theorem qPochhammer_zero {R : Type*} [CommRing R] (q : R) : qPochhammer q 0 = 1 := by
  simp [qPochhammer]

theorem qPochhammer_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer q (n + 1) = qPochhammer q n * (1 - q ^ (n + 1)) := by
  simp [qPochhammer, Finset.prod_range_succ]

theorem qPochhammer_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (qPochhammer q n) = qPochhammer (f q) n := by
  simp [qPochhammer, map_prod]

@[simp, norm_cast] theorem qPochhammer_ofReal (q : ℝ) (n : ℕ) :
    ((qPochhammer q n : ℝ) : ℂ) = qPochhammer (q : ℂ) n :=
  qPochhammer_map Complex.ofRealHom q n

@[simp, norm_cast] theorem durfeeSeries_ofReal (q : ℝ) :
    ((durfeeSeries q : ℝ) : ℂ) = durfeeSeries (q : ℂ) := by
  simp only [durfeeSeries, Complex.ofReal_tsum]
  push_cast
  rfl

@[simp, norm_cast] theorem rogersRamanujanG_ofReal (q : ℝ) :
    ((rogersRamanujanG q : ℝ) : ℂ) = rogersRamanujanG (q : ℂ) := by
  simp only [rogersRamanujanG, Complex.ofReal_tsum]
  push_cast
  rfl

@[simp, norm_cast] theorem rogersRamanujanH_ofReal (q : ℝ) :
    ((rogersRamanujanH q : ℝ) : ℂ) = rogersRamanujanH (q : ℂ) := by
  simp only [rogersRamanujanH, Complex.ofReal_tsum]
  push_cast
  rfl

/-- On the imaginary axis, `E(it) = e^{πt/12} P(e^{-2πt})` is the image of a real number. -/
theorem durfeeE_I_mul (t : ℝ) :
    durfeeE (I * t) = ((Real.exp (π * t / 12) * durfeeSeries (Real.exp (-2 * π * t)) : ℝ) : ℂ) := by
  rw [durfeeE]
  push_cast
  rw [show -(2 * (π : ℂ) * I * (I * t)) / 24 = (π : ℂ) * t / 12 by
    linear_combination -(π : ℂ) * t / 12 * Complex.I_sq]
  rw [show 2 * (π : ℂ) * I * (I * t) = -2 * (π : ℂ) * t by
    linear_combination 2 * (π : ℂ) * t * Complex.I_sq]

end EulerianModularity
