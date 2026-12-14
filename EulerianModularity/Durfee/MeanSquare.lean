/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.JacobiProduct
public import EulerianModularity.Lattice.Profile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A weighted mean square of `L_q`

For `t > 0` let `q = e^{-2πt}`, and for `0 ≤ a, b ≤ 1` let `Y = e^{2πib}` and
`z = q^{a-1/2} Y`. We define
`K_t(a,b) = q^{B₂(a)} |L_q(q^{a-1/2} Y)|²` and `J(t) = ∫₀¹ ∫₀¹ K_t(a,b) db da` [(3.6)], where
`B₂(a) = a² - a + 1/6`, and prove [Lemma 3.3]
`K_t(a,b) = E(it)² |∑_{k ∈ ℤ} (-1)^k e^{-πt(k+a-1/2)²} e^{2πibk}|²` [(3.7)] and
`J(t) = E(it)² / √(2t)` [(3.8)], together with the unsquared identity (3.9).
The doubled series is integrated termwise using absolute summability. Fourier orthogonality
leaves only the diagonal terms, whose translates tile the real line with half-open unit intervals.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real Function

open Complex MeasureTheory Set

/-- The shifted Gaussian sum `∑_{k ∈ ℤ} (-1)^k e^{-πt(k+a-1/2)²} Y^k`. -/
@[expose] def shiftedGaussianSum (t a : ℝ) (Y : ℂ) : ℂ :=
  ∑' k : ℤ, (-1 : ℂ) ^ k * (Real.exp (-π * t * (k + a - 1 / 2) ^ 2) : ℂ) * Y ^ k

/-- `K_t(a,b) = q^{B₂(a)} |L_q(q^{a-1/2} e^{2πib})|²` with `q = e^{-2πt}` [(3.6)]. -/
@[expose] def kernelK (t a b : ℝ) : ℝ :=
  Real.exp (-2 * π * t * bernoulliTwo a) *
    ‖jacobiL (Real.exp (-2 * π * t))
      ((Real.exp (-2 * π * t * (a - 1 / 2)) : ℂ) * cexp (2 * π * I * b))‖ ^ 2

/-- `J(t) = ∫₀¹ ∫₀¹ K_t(a,b) db da` [(3.6)]. -/
@[expose] def meanSquareJ (t : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, kernelK t a b

private theorem exp_int_mul_real (x : ℝ) (k : ℤ) :
    Real.exp (k * x) = Real.exp x ^ k := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.exp_int_mul _ _

/-- The unsquared identity (3.9):
`q^{B₂(a)/2} L_q(q^{a-1/2} Y) = E(it) ∑_{k ∈ ℤ} (-1)^k e^{-πt(k+a-1/2)²} Y^k`. -/
theorem phase_identity {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    (Real.exp (-π * t * bernoulliTwo a) : ℂ) *
        jacobiL (Real.exp (-2 * π * t))
          ((Real.exp (-2 * π * t * (a - 1 / 2)) : ℂ) * cexp (2 * π * I * b)) =
      durfeeE (I * t) * shiftedGaussianSum t a (cexp (2 * π * I * b)) := by
  have hq : Real.exp (-2 * π * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos ht])
  have hs := hasSum_jacobiL (Real.exp_pos _) hq
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero (-2 * π * t * (a - 1 / 2))))
      (Complex.exp_ne_zero (2 * π * I * b)))
  have hw := hs.mul_left ((Real.exp (-π * t * bernoulliTwo a) : ℝ) : ℂ)
  rw [durfeeE_I_mul, ofReal_mul, shiftedGaussianSum, ← tsum_mul_left]
  rw [← hw.tsum_eq]
  refine tsum_congr fun k => ?_
  have hroot : Real.sqrt (Real.exp (-2 * π * t)) = Real.exp (-π * t) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-π * t)).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have he : -π * t * bernoulliTwo a + (k ^ 2 : ℤ) * (-π * t) +
      k * (-2 * π * t * (a - 1 / 2)) =
      π * t / 12 + -π * t * ((k : ℝ) + a - 1 / 2) ^ 2 := by
    rw [bernoulliTwo_eq]
    push_cast
    ring
  rw [hroot, mul_zpow, ← ofReal_zpow, ← exp_int_mul_real, ← exp_int_mul_real,
    ← durfeeSeries_ofReal]
  calc
    _ = ((Real.exp (-π * t * bernoulliTwo a) * Real.exp ((k ^ 2 : ℤ) * (-π * t)) *
          Real.exp (k * (-2 * π * t * (a - 1 / 2))) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * cexp (2 * π * I * b) ^ k *
            (durfeeSeries (Real.exp (-2 * π * t)) : ℂ)) := by push_cast; ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, he, Real.exp_add, ofReal_mul, durfeeSeries_ofReal]
      ring

/-- **Lemma 3.3, (3.7).** -/
theorem kernelK_eq {t : ℝ} (ht : 0 < t) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (kernelK t a b : ℂ) = durfeeE (I * t) ^ 2 * (‖shiftedGaussianSum t a (cexp
        (2 * π * I * b))‖ ^ 2 : ℝ) := by
  have hphase (x y : Icc (0 : ℝ) 1) := phase_identity ht x.val y.val
  have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hphase ⟨a, ha⟩ ⟨b, hb⟩)
  dsimp only at h
  change _ ^ (2 : ℕ) = _ ^ (2 : ℕ) at h
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, mul_pow] at h
  have he : Real.exp (-π * t * bernoulliTwo a) ^ 2 =
      Real.exp (-2 * π * t * bernoulliTwo a) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he] at h
  rw [kernelK, h, durfeeE_I_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact ofReal_mul _ _ |>.trans (by rw [ofReal_pow])

private theorem summable_gaussian {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Summable fun k : ℤ => Real.exp (-π * t * (k + a - 1 / 2) ^ 2) := by
  let q := Real.exp (-2 * π * t)
  let z := Real.exp (-2 * π * t * (a - 1 / 2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have hP := durfeeSeries_pos (Real.exp_pos (-2 * π * t)) hq
  have hs := (hasSum_jacobiL (q := q) (Real.exp_pos _) hq
    (z := (z : ℂ)) (ofReal_ne_zero.mpr (Real.exp_ne_zero _))).summable.norm
  have hroot : Real.sqrt q = Real.exp (-π * t) := by
    dsimp [q]
    rw [← Real.sqrt_sq (Real.exp_pos (-π * t)).le, ← Real.exp_nat_mul]
    congr 2
    ring
  refine (hs.mul_left (Real.exp (-π * t * (a - 1 / 2) ^ 2) / durfeeSeries q)).congr ?_
  intro k
  have hz : 0 < z := Real.exp_pos _
  change 0 < durfeeSeries q at hP
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_real,
    hroot, Real.norm_of_nonneg (Real.exp_pos (-π * t)).le,
    Real.norm_of_nonneg hz.le, ← durfeeSeries_ofReal, norm_real, Real.norm_of_nonneg hP.le]
  rw [← exp_int_mul_real, show z ^ k = Real.exp (k * (-2 * π * t * (a - 1 / 2))) from
    (exp_int_mul_real _ _).symm]
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hP.ne', ← Real.exp_add,
      ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_character (m : ℤ) :
    ∫ b in (0 : ℝ)..1, cexp (2 * π * I * (m : ℂ) * b) = if m = 0 then 1 else 0 := by
  by_cases h : m = 0
  · simp [h]
  · have hc : 2 * (π : ℂ) * I * (m : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr h)
    rw [integral_exp_mul_complex hc]
    simp [h, Complex.exp_int_mul, mul_comm (2 * (π : ℂ) * I) (m : ℂ), exp_two_pi_mul_I]

private def character (k : ℤ) (b : ℝ) : ℂ := cexp (2 * π * I * (k : ℂ) * b)

private theorem norm_character (k : ℤ) (b : ℝ) : ‖character k b‖ = 1 := by
  unfold character
  rw [Complex.norm_exp]
  simp [mul_re, mul_im]

private theorem character_mul_conj (k l : ℤ) (b : ℝ) :
    character k b * (starRingEnd ℂ) (character l b) = character (k - l) b := by
  unfold character
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, Int.cast_sub]
  ring

private def fourierPair (c : ℤ → ℂ) (p : ℤ × ℤ) (b : ℝ) : ℂ :=
  c p.1 * (starRingEnd ℂ) (c p.2) * character (p.1 - p.2) b

private theorem fourier_mul_conj (c : ℤ → ℂ) (p : ℤ × ℤ) (b : ℝ) :
    (c p.1 * character p.1 b) * (starRingEnd ℂ) (c p.2 * character p.2 b) =
      fourierPair c p b := by
  rw [map_mul, fourierPair, ← character_mul_conj]
  ring

private theorem norm_fourierPair (c : ℤ → ℂ) (p : ℤ × ℤ) (b : ℝ) :
    ‖fourierPair c p b‖ = ‖c p.1 * c p.2‖ := by
  simp only [fourierPair, norm_mul, norm_conj, norm_character, mul_one]

private theorem fourier_square (c : ℤ → ℂ) (hc : Summable fun k => ‖c k‖) (b : ℝ) :
    ((‖∑' k, c k * character k b‖ ^ 2 : ℝ) : ℂ) = ∑' p, fourierPair c p b := by
  have hu : Summable fun k => c k * character k b :=
    (hc.congr (fun k => by rw [norm_mul, norm_character, mul_one])).of_norm
  have hv : Summable fun k => (starRingEnd ℂ) (c k * character k b) :=
    (hc.congr (fun k => by rw [norm_conj, norm_mul, norm_character, mul_one])).of_norm
  rw [Complex.sq_norm, ← Complex.mul_conj, Complex.conj_tsum, hu.tsum_mul_tsum hv]
  · exact tsum_congr fun p => fourier_mul_conj c p b
  · apply (hc.mul_norm hc |>.congr ?_).of_norm
    intro p
    rw [fourier_mul_conj, norm_fourierPair]

private theorem integral_fourierPair (c : ℤ → ℂ) (p : ℤ × ℤ) :
    (∫ b in Ioc (0 : ℝ) 1, fourierPair c p b) =
      if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp only [fourierPair, intervalIntegral.integral_const_mul, character, integral_character,
    sub_eq_zero]
  split_ifs with he
  · rw [← he, mul_one, Complex.mul_conj, Complex.sq_norm]
  · exact mul_zero _

private theorem integral_fourier_square (c : ℤ → ℂ) (hc : Summable fun k => ‖c k‖) :
    (∫ b in (0 : ℝ)..1, ‖∑' k, c k * character k b‖ ^ 2) = ∑' k, ‖c k‖ ^ 2 := by
  have hi (p : ℤ × ℤ) : IntegrableOn (fourierPair c p) (Ioc (0 : ℝ) 1) := by
    have hcont : Continuous (fourierPair c p) := by unfold fourierPair character; fun_prop
    exact (hcont.intervalIntegrable 0 1).1
  have hs : Summable fun p => ∫ b in Ioc (0 : ℝ) 1, ‖fourierPair c p b‖ :=
    (hc.mul_norm hc).congr fun p => by simp [norm_fourierPair, MeasureTheory.integral_const,
        measureReal_restrict_apply,
      Real.volume_real_Ioc]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one, ofReal_tsum]
  simp_rw [fourier_square c hc]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [integral_fourierPair]
  have hinj : Function.Injective (fun k : ℤ => (k, k)) := fun _ _ h => congrArg Prod.fst h
  symm
  convert hinj.tsum_eq (f := fun p => if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0) ?_ using 1
  · simp
  · intro p hp
    have he : p.1 = p.2 := by
      by_contra h
      apply hp
      simp [h]
    exact ⟨p.1, Prod.ext rfl he⟩

private theorem integral_gaussian_square {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ b in (0 : ℝ)..1, ‖shiftedGaussianSum t a (cexp (2 * π * I * b))‖ ^ 2) =
      ∑' k : ℤ, Real.exp (-2 * π * t * (k + a - 1 / 2) ^ 2) := by
  let d (k : ℤ) := Real.exp (-π * t * (k + a - 1 / 2) ^ 2)
  let c (k : ℤ) : ℂ := (-1 : ℂ) ^ k * (d k : ℂ)
  have hc (k : ℤ) : ‖c k‖ = d k := by
    have hd : 0 ≤ d k := (Real.exp_pos _).le
    simp only [c, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_real,
      Real.norm_of_nonneg hd]
  have hshift (b : ℝ) :
      shiftedGaussianSum t a (cexp (2 * π * I * b)) = ∑' k, c k * character k b := by
    refine tsum_congr fun k => ?_
    change c k * cexp (2 * π * I * b) ^ k = c k * character k b
    rw [← Complex.exp_int_mul, character]
    congr 2
    ring
  simp_rw [hshift]
  rw [integral_fourier_square c ((summable_gaussian ht a).congr fun k => (hc k).symm)]
  refine tsum_congr fun k => ?_
  rw [hc]
  dsimp only [d]
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem integral_gaussian_tiling {t : ℝ} (ht : 0 < t) :
    (∫ a in (0 : ℝ)..1, ∑' k : ℤ, Real.exp (-2 * π * t * (k + a - 1 / 2) ^ 2)) =
      ∫ x : ℝ, Real.exp (-2 * π * t * x ^ 2) := by
  let g (x : ℝ) := Real.exp (-2 * π * t * x ^ 2)
  let U (k : ℤ) := Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hi : Integrable g := by
    simpa [g, neg_mul] using integrable_exp_neg_mul_sq (b := 2 * π * t) (by positivity)
  have hU : ∀ k, MeasurableSet (U k) := fun _ => measurableSet_Ioc
  have hdisj : Pairwise (Disjoint on U) := by
    have hordered (k l : ℤ) (h : k < l) : Disjoint (U k) (U l) := by
      have hh : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l by omega)
      exact Ioc_disjoint_Ioc_of_le (by linarith)
    intro k l hkl
    exact hkl.lt_or_gt.elim (hordered k l) fun h => (hordered l k h).symm
  have hcover : ⋃ k, U k = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌈x - 1 / 2⌉, ?_⟩
    exact ⟨by linarith [Int.ceil_lt_add_one (x - 1 / 2)],
      by linarith [Int.le_ceil (x - 1 / 2)]⟩
  have htranslate (k : ℤ) :
      ∫ a in Ioc (0 : ℝ) 1, g (k + a - 1 / 2) = ∫ x in U k, g x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (show (k : ℝ) - 1 / 2 ≤ k + 1 / 2 by linarith)]
    have hl : (fun a : ℝ => g (k + a - 1 / 2)) = fun a => g (a + ((k : ℝ) - 1 / 2)) := by
      funext a
      congr 1
      ring
    rw [hl, intervalIntegral.integral_comp_add_right, zero_add]
    congr 1
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ a in Ioc (0 : ℝ) 1, ∑' k : ℤ, g (k + a - 1 / 2)) = ∫ x : ℝ, g x
  have hgc (k : ℤ) : Continuous (fun a : ℝ => g (k + a - 1 / 2)) := by unfold g; fun_prop
  have hgi (k : ℤ) : IntegrableOn (fun a : ℝ => g (k + a - 1 / 2)) (Ioc 0 1) :=
    (hgc k).intervalIntegrable 0 1 |>.1
  rw [← integral_tsum_of_summable_integral_norm hgi]
  · simp_rw [htranslate]
    rw [← integral_iUnion hU hdisj hi.integrableOn, hcover, Measure.restrict_univ]
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun a => norm_nonneg _) ?_
      ((summable_gaussian ht 0).mul_left (Real.exp (2 * π * t)))
    intro k
    have hb : ∀ a ∈ Ioc (0 : ℝ) 1, ‖g (k + a - 1 / 2)‖ ≤
        Real.exp (2 * π * t) * Real.exp (-π * t * (k + 0 - 1 / 2) ^ 2) := by
      intro a ha
      dsimp only [g]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2, mul_nonneg ha.1.le (sub_nonneg.mpr ha.2)]
      have hsq : ((k : ℝ) - 1 / 2) ^ 2 ≤ 2 * ((k : ℝ) + a - 1 / 2) ^ 2 + 2 := by
        nlinarith [sq_nonneg ((k : ℝ) + 2 * a - 1 / 2)]
      nlinarith [mul_nonneg (mul_pos Real.pi_pos ht).le (sub_nonneg.mpr hsq)]
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, Real.exp (2 * π * t) *
          Real.exp (-π * t * (k + 0 - 1 / 2) ^ 2) :=
        setIntegral_mono_on ((hgc k).norm.intervalIntegrable 0 1).1
          (continuous_const.intervalIntegrable 0 1).1 measurableSet_Ioc hb
      _ = _ := by simp [MeasureTheory.integral_const, measureReal_restrict_apply,
          Real.volume_real_Ioc]

/-- **Lemma 3.3, (3.8).** `J(t) = E(it)² / √(2t)`. -/
theorem meanSquareJ_eq {t : ℝ} (ht : 0 < t) :
    (meanSquareJ t : ℂ) = durfeeE (I * t) ^ 2 / (Real.sqrt (2 * t) : ℂ) := by
  let e := Real.exp (π * t / 12) * durfeeSeries (Real.exp (-2 * π * t))
  have he : durfeeE (I * t) = (e : ℂ) := durfeeE_I_mul t
  have hk (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      kernelK t a b = e ^ 2 * ‖shiftedGaussianSum t a (cexp (2 * π * I * b))‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [ofReal_mul, ofReal_pow e, ← he]
    exact kernelK_eq ht ha hb
  rw [he, ← ofReal_pow, ← ofReal_div]
  congr 1
  unfold meanSquareJ
  calc
    _ = ∫ a in (0 : ℝ)..1, e ^ 2 * ∑' k : ℤ, Real.exp (-2 * π * t * (k + a - 1 / 2) ^ 2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro a ha
      dsimp only
      rw [← integral_gaussian_square ht a, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun b hb => hk a b ha hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_gaussian_tiling ht]
      have hπ : π / (2 * π * t) = 1 / (2 * t) := by field_simp [Real.pi_ne_zero, ht.ne']
      have hg : (fun x : ℝ => Real.exp (-2 * π * t * x ^ 2)) =
          fun x : ℝ => Real.exp (-(2 * π * t) * x ^ 2) := by
        funext x
        congr 1
        ring
      rw [hg, integral_gaussian, hπ, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]

end EulerianModularity
