/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.RogersRamanujan.ThetaInversion
public import EulerianModularity.RogersRamanujan.VectorModular
public import EulerianModularity.Durfee.Modularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Modularity of the Rogers–Ramanujan series

**Theorem 1.2.** The vector `F = (g, h)`, `g(τ) = q^{-1/60} G(q)`, `h(τ) = q^{11/60} H(q)`, is a
weakly holomorphic vector-valued modular function of weight zero for `SL₂(ℤ)`, with
`F(τ + 1) = D F(τ)` and `F(-1/τ) = 𝒮 F(τ)`, where `D = diag(ζ₆₀⁻¹, ζ₆₀¹¹)` and
`𝒮 = (2/√5) [[sin(2π/5), sin(π/5)], [sin(π/5), -sin(2π/5)]]`. The proof [Section 7.3] combines
the factorization (6.7), the inversion matrix (7.5) and Theorem 1.1 on the imaginary axis,
extends by the identity theorem, and builds `ρ` from the generators `S`, `T` of `SL₂(ℤ)`.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Matrix Filter Topology
open scoped UpperHalfPlane
open scoped MatrixGroups Manifold

/-- `ζ_m = e^{2πi/m}`. -/
@[expose] def rootOfUnity (m : ℕ) : ℂ := cexp (2 * π * I / m)

/-- The translation matrix `D = ρ(T) = diag(ζ₆₀⁻¹, ζ₆₀¹¹)`. -/
@[expose] def rrTMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![rootOfUnity 60 ^ (-1 : ℤ), 0; 0, rootOfUnity 60 ^ (11 : ℤ)]

/-- The inversion matrix `𝒮 = ρ(S) = (2/√5) [[sin(2π/5), sin(π/5)], [sin(π/5), -sin(2π/5)]]`. -/
@[expose] def rrSMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / Real.sqrt 5 : ℝ) : ℂ) •
    !![(Real.sin (2 * π / 5) : ℂ), (Real.sin (π / 5) : ℂ);
      (Real.sin (π / 5) : ℂ), -(Real.sin (2 * π / 5) : ℂ)]

/-- The vector `F(τ) = (g(τ), h(τ))` on the upper half-plane. -/
@[expose] def rrVector (τ : ℍ) : Fin 2 → ℂ := ![normalizedG τ, normalizedH τ]

private theorem exp_tau_add_one (τ : ℂ) :
    cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
  rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]

/-- `F(τ + 1) = D F(τ)`. -/
theorem rrVector_add_one (τ : ℂ) :
    ![normalizedG (τ + 1), normalizedH (τ + 1)] = rrTMatrix *ᵥ ![normalizedG τ, normalizedH τ] := by
  rw [mulVec_fin_two]
  ext i
  fin_cases i
  · change normalizedG (τ + 1) = rootOfUnity 60 ^ (-1 : ℤ) * normalizedG τ + 0 * normalizedH τ
    rw [zero_mul, add_zero, normalizedG, exp_tau_add_one, normalizedG, _root_.zpow_neg, zpow_one]
    rw [show -(2 * π * I * (τ + 1)) / 60 = -(2 * π * I / 60) + -(2 * π * I * τ) / 60 by ring,
      exp_add, Complex.exp_neg, mul_assoc, rootOfUnity]
    norm_num
  · change normalizedH (τ + 1) = 0 * normalizedG τ + rootOfUnity 60 ^ (11 : ℤ) * normalizedH τ
    rw [zero_mul, zero_add, normalizedH, exp_tau_add_one, normalizedH]
    rw [show 11 * (2 * π * I * (τ + 1)) / 60 = (11 : ℕ) * (2 * π * I / 60) +
      11 * (2 * π * I * τ) / 60 by norm_num; ring, exp_add, exp_nat_mul, mul_assoc, rootOfUnity]
    norm_num

/-- `F(i/t) = 𝒮 F(it)` for `t > 0` [Section 7.3]. -/
theorem rrVector_I_div {t : ℝ} (ht : 0 < t) :
    ![normalizedG (I / t), normalizedH (I / t)] =
      rrSMatrix *ᵥ ![normalizedG (I * t), normalizedH (I * t)] := by
  have hdiv : I / (t : ℂ) = I * (↑t⁻¹ : ℂ) := by simp [div_eq_mul_inv]
  have hE := durfeeE_I_div ht
  have hθ := rrTheta_inversion ht
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), rrTheta_cosMatrix_eq_sinMatrix,
    mulVec_fin_two] at hθ
  have h₀ := congrFun hθ (0 : Fin 2)
  have h₁ := congrFun hθ (1 : Fin 2)
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_fin_one,
    of_apply, cons_val'] at h₀ h₁
  have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  have h₀c := congrArg Complex.ofReal h₀
  have h₁c := congrArg Complex.ofReal h₁
  push_cast at h₀c h₁c
  rw [hdiv, normalizedG_I_mul (inv_pos.2 ht), normalizedH_I_mul (inv_pos.2 ht),
    normalizedG_I_mul ht, normalizedH_I_mul ht, ← hdiv, hE, rrSMatrix, smul_mulVec, mulVec_fin_two]
  ext i
  fin_cases i
  · change (↑(Real.sqrt t) : ℂ)⁻¹ * durfeeE (I * ↑t) * ↑(rrTheta 1 t⁻¹) =
      (↑(2 / Real.sqrt 5 : ℝ) : ℂ) *
        (↑(Real.sin (2 * π / 5)) * (durfeeE (I * ↑t) * ↑(rrTheta 1 t)) +
          ↑(Real.sin (π / 5)) * (durfeeE (I * ↑t) * ↑(rrTheta 3 t)))
    push_cast
    field_simp at h₀c ⊢
    linear_combination durfeeE (I * ↑t) * h₀c
  · change (↑(Real.sqrt t) : ℂ)⁻¹ * durfeeE (I * ↑t) * ↑(rrTheta 3 t⁻¹) =
      (↑(2 / Real.sqrt 5 : ℝ) : ℂ) *
        (↑(Real.sin (π / 5)) * (durfeeE (I * ↑t) * ↑(rrTheta 1 t)) +
          -↑(Real.sin (2 * π / 5)) * (durfeeE (I * ↑t) * ↑(rrTheta 3 t)))
    push_cast
    field_simp at h₁c ⊢
    linear_combination durfeeE (I * ↑t) * h₁c

private theorem differentiableOn_rrComponents :
    DifferentiableOn ℂ (fun z => ![normalizedG z, normalizedH z]) {z : ℂ | 0 < z.im} := by
  rw [differentiableOn_pi]
  intro i
  fin_cases i
  · exact differentiableOn_normalizedG
  · exact differentiableOn_normalizedH

private theorem neg_one_div_mem_upper {z : ℂ} (hz : z ∈ {z : ℂ | 0 < z.im}) :
    -1 / z ∈ {z : ℂ | 0 < z.im} := by
  change 0 < (-1 / z).im
  change 0 < z.im at hz
  have hne : z ≠ 0 := by
    rintro rfl
    simp at hz
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.mpr hne)

/-- `F(-1/τ) = 𝒮 F(τ)` on the upper half-plane. -/
theorem rrVector_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    ![normalizedG (-1 / τ), normalizedH (-1 / τ)] =
      rrSMatrix *ᵥ ![normalizedG τ, normalizedH τ] := by
  let U : Set ℂ := {z | 0 < z.im}
  let F : ℂ → Fin 2 → ℂ := fun z => ![normalizedG z, normalizedH z]
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hF : DifferentiableOn ℂ F U := differentiableOn_rrComponents
  have hl : DifferentiableOn ℂ (fun z => F (-1 / z)) U := by
    apply hF.comp _ (fun _ hz => neg_one_div_mem_upper hz)
    apply (differentiableOn_const (-1 : ℂ)).div differentiableOn_id
    intro z hz he
    change 0 < z.im at hz
    change z = 0 at he
    simp [he] at hz
  have hr : DifferentiableOn ℂ (fun z => rrSMatrix *ᵥ F z) U :=
    rrSMatrix.mulVecLin.toContinuousLinearMap.differentiable.comp_differentiableOn hF
  refine (hl.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure (hr.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp [U]) ?_ hτ
  let line : ℝ → ℂ := fun t => I * (t : ℂ)
  have hline : Continuous line := continuous_const.mul continuous_ofReal
  have hmem : (1 : ℝ) ∈ closure (Set.Ioo 1 2) := by
    rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact ⟨le_rfl, by norm_num⟩
  refine closure_mono (s := line '' Set.Ioo 1 2) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have htpos : 0 < t := zero_lt_one.trans ht.1
    have hne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    refine ⟨?_, ?_⟩
    · change F (-1 / (I * (t : ℂ))) = rrSMatrix *ᵥ F (I * (t : ℂ))
      rw [show (-1 : ℂ) / (I * t) = I / t by field_simp [I_ne_zero]; rw [I_sq]]
      exact rrVector_I_div htpos
    · intro he
      have hh : t = 1 := by simpa [line, mul_im] using congrArg im (show line t = I from he)
      exact ht.1.ne hh.symm
  · have hi := image_closure_subset_closure_image hline ⟨1, hmem, rfl⟩
    simpa [line] using hi

/-- Each component of the normalized Rogers–Ramanujan vector is holomorphic on `ℍ`. -/
theorem mdifferentiable_rrVector (i : Fin 2) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => rrVector τ i := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_pi.mp differentiableOn_rrComponents i).congr ?_
  intro z hz
  change 0 < z.im at hz
  simp [rrVector, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem exp_tau_mem_unitBall (τ : ℍ) :
    cexp (2 * π * I * (τ : ℂ)) ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * π * I * (τ : ℂ)).re = -(2 * π * (τ : ℂ).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, neg_lt_zero]
  exact mul_pos (mul_pos two_pos Real.pi_pos) τ.2

private theorem rogersRamanujan_at_zero :
    rogersRamanujanG (0 : ℂ) = 1 ∧ rogersRamanujanH (0 : ℂ) = 1 := by
  constructor
  · unfold rogersRamanujanG
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow (pow_ne_zero 2 hn), zero_div]
  · unfold rogersRamanujanH
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow (by omega : n ^ 2 + n ≠ 0), zero_div]

private theorem hasSum_normalizedTaylor {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℤ) :
    ∃ a : ℕ → ℂ, a 0 = f 0 ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ => a n * cexp (2 * π * I * ↑(60 * (n : ℤ) + k) * (τ : ℂ) / 60))
        (cexp (2 * π * I * k * (τ : ℂ) / 60) * f (cexp (2 * π * I * (τ : ℂ)))) := by
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0, by simp, fun τ => ?_⟩
  have hs := (hasSum_taylorSeries_on_ball hf (exp_tau_mem_unitBall τ)).mul_left
    (cexp (2 * π * I * k * (τ : ℂ) / 60))
  refine hs.congr_fun fun n => ?_
  simp only [sub_zero, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [show 2 * π * I * (60 * (n : ℂ) + (k : ℂ)) * (τ : ℂ) / 60 =
    2 * π * I * k * (τ : ℂ) / 60 + (n : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
    exp_add, exp_nat_mul]
  ring

/-- The first component has exponents `-1 + 60n` in `q^{1/60}`, with leading coefficient one. -/
theorem hasSum_normalizedG :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ => a n * cexp (2 * π * I * ↑(60 * (n : ℤ) - 1) * (τ : ℂ) / 60))
        (normalizedG τ) := by
  obtain ⟨a, ha, hs⟩ := hasSum_normalizedTaylor differentiableOn_rogersRamanujanG (-1)
  refine ⟨a, ha.trans rogersRamanujan_at_zero.1, fun τ => ?_⟩
  simpa [normalizedG, sub_eq_add_neg, neg_div] using hs τ

/-- The second component has exponents `11 + 60n` in `q^{1/60}`, with leading coefficient one. -/
theorem hasSum_normalizedH :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ => a n * cexp (2 * π * I * ↑(60 * (n : ℤ) + 11) * (τ : ℂ) / 60))
        (normalizedH τ) := by
  obtain ⟨a, ha, hs⟩ := hasSum_normalizedTaylor differentiableOn_rogersRamanujanH 11
  refine ⟨a, ha.trans rogersRamanujan_at_zero.2, fun τ => ?_⟩
  simpa [normalizedH, mul_comm, mul_left_comm, mul_assoc] using hs τ

/-- Extend by zero from one residue class of Laurent exponents; no index lies below `k`. -/
private theorem hasSum_extend_normalizedTaylor {f : ℍ → ℂ} (k : ℤ) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ,
      HasSum (fun n : ℕ => a n * cexp (2 * π * I * ↑(60 * (n : ℤ) + k) * (τ : ℂ) / 60)) (f τ)) :
    ∃ c : ℤ → ℂ, (∀ m < k, c m = 0) ∧ ∀ τ : ℍ,
      HasSum (fun m : ℤ => c m * cexp (2 * π * I * m * (τ : ℂ) / 60)) (f τ) := by
  let e : ℕ → ℤ := fun n => 60 * (n : ℤ) + k
  let c : ℤ → ℂ := Function.extend e a 0
  have he : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    omega
  have hzero (m : ℤ) (hm : m ∉ Set.range e) : c m = 0 :=
    Function.extend_apply' (f := e) a 0 m hm
  refine ⟨c, fun m hm => hzero m ?_, fun τ => ?_⟩
  · rintro ⟨n, rfl⟩
    dsimp [e] at hm
    omega
  · apply (he.hasSum_iff (fun m hm => by rw [hzero m hm, zero_mul])).mp
    refine (ha τ).congr_fun fun n => ?_
    rw [Function.comp_apply, show c (e n) = a n from he.extend_apply a 0 n]

private theorem rrVector_expansion (i : Fin 2) :
    ∃ (m₀ : ℤ) (c : ℤ → ℂ), (∀ m < m₀, c m = 0) ∧ ∀ τ : ℍ,
      HasSum (fun m : ℤ => c m * cexp (2 * π * I * m * (τ : ℂ) / (60 : ℕ))) (rrVector τ i) := by
  fin_cases i
  · obtain ⟨a, _, ha⟩ := hasSum_normalizedG
    obtain ⟨c, hc, hs⟩ := hasSum_extend_normalizedTaylor (-1) a (by simpa [sub_eq_add_neg] using ha)
    exact ⟨-1, c, hc, hs⟩
  · obtain ⟨a, _, ha⟩ := hasSum_normalizedH
    obtain ⟨c, hc, hs⟩ := hasSum_extend_normalizedTaylor 11 a ha
    exact ⟨11, c, hc, hs⟩

private def imagPoint (t : ℝ) (ht : 0 < t) : ℍ := ⟨I * (t : ℂ), by
  simpa [Complex.mul_im] using ht⟩

private def imagQ (t : ℝ) : ℂ := cexp (2 * π * I * (I * (t : ℂ)))

private theorem imagQ_eq (t : ℝ) : imagQ t = (Real.exp (-2 * π * t) : ℂ) := by
  rw [ofReal_exp]
  unfold imagQ
  push_cast
  congr 1
  linear_combination 2 * (π : ℂ) * (t : ℂ) * I_sq

/-- Both normalized Rogers–Ramanujan functions are positive real numbers on the positive
imaginary axis. -/
theorem rrComponents_pos_on_imag {t : ℝ} (ht : 0 < t) :
    ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
      normalizedG (I * (t : ℂ)) = (g : ℂ) ∧ normalizedH (I * (t : ℂ)) = (h : ℂ) := by
  have hq₀ := Real.exp_pos (-2 * π * t)
  have hq₁ : Real.exp (-2 * π * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos ht]
  refine ⟨Real.exp (2 * π * t / 60) * rogersRamanujanG (Real.exp (-2 * π * t)),
    Real.exp (11 * (-2 * π * t) / 60) * rogersRamanujanH (Real.exp (-2 * π * t)),
    mul_pos (Real.exp_pos _) (rogersRamanujanG_pos hq₀ hq₁),
    mul_pos (Real.exp_pos _) (rogersRamanujanH_pos hq₀ hq₁), ?_, ?_⟩
  · unfold normalizedG
    change cexp _ * rogersRamanujanG (imagQ t) = _
    rw [imagQ_eq, ← rogersRamanujanG_ofReal]
    push_cast [ofReal_exp]
    congr 2
    linear_combination -(2 * (π : ℂ) * (t : ℂ) / 60) * I_sq
  · unfold normalizedH
    change cexp _ * rogersRamanujanH (imagQ t) = _
    rw [imagQ_eq, ← rogersRamanujanH_ofReal]
    push_cast [ofReal_exp]
    congr 2
    linear_combination (11 * (2 * (π : ℂ) * (t : ℂ)) / 60) * I_sq

private theorem rrComponents_ne_zero_on_imag {t : ℝ} (ht : 0 < t) :
    normalizedG (I * (t : ℂ)) ≠ 0 ∧ normalizedH (I * (t : ℂ)) ≠ 0 := by
  obtain ⟨g, h, hg, hh, eg, eh⟩ := rrComponents_pos_on_imag ht
  exact ⟨eg ▸ ofReal_ne_zero.mpr hg.ne', eh ▸ ofReal_ne_zero.mpr hh.ne'⟩

private theorem exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => (Real.exp (-a * t) : ℂ)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -a * t) atTop atBot := by
    refine tendsto_atBot.mpr fun b => (eventually_ge_atTop (-b / a)).mono fun t ht => ?_
    have hb := (div_le_iff₀ ha).mp ht
    linarith
  simpa only [Function.comp_def, ofReal_zero] using
    continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hneg)

/-- The quotient of Eulerian series is the asymptotic factor with limit one in `h(it)/g(it)`. -/
private theorem tendsto_rrSeries_ratio :
    Tendsto (fun t => rogersRamanujanH (imagQ t) / rogersRamanujanG (imagQ t)) atTop (𝓝 1) := by
  have hq : Tendsto imagQ atTop (𝓝 0) :=
    (exp_neg_mul_atTop (a := 2 * π) (by positivity)).congr' <|
      Eventually.of_forall fun t => by simp only [imagQ_eq, neg_mul]
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds _ zero_lt_one
  have hmem : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hg := (continuousWithinAt_iff_continuousAt hball).mp
    (differentiableOn_rogersRamanujanG.continuousOn _ hmem)
  have hh := (continuousWithinAt_iff_continuousAt hball).mp
    (differentiableOn_rogersRamanujanH.continuousOn _ hmem)
  have hratio := (hh.tendsto.comp hq).div (hg.tendsto.comp hq)
    (rogersRamanujan_at_zero.1.symm ▸ one_ne_zero)
  change Tendsto (fun t => rogersRamanujanH (imagQ t) / rogersRamanujanG (imagQ t)) atTop
    (𝓝 (rogersRamanujanH 0 / rogersRamanujanG 0)) at hratio
  simpa only [rogersRamanujan_at_zero.1, rogersRamanujan_at_zero.2, div_one] using hratio

private theorem normalized_ratio_imag (t : ℝ) :
    normalizedH (I * (t : ℂ)) / normalizedG (I * (t : ℂ)) =
      (Real.exp (-(2 * π / 5) * t) : ℂ) *
        (rogersRamanujanH (imagQ t) / rogersRamanujanG (imagQ t)) := by
  unfold normalizedG normalizedH
  rw [mul_div_mul_comm, ← exp_sub, ofReal_exp]
  push_cast
  congr 2
  calc
    _ = (2 * (π : ℂ) * (t : ℂ) / 5) * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

/-- The ratio `h(it)/g(it)` tends to zero as `t` tends to positive infinity. -/
theorem tendsto_normalized_ratio :
    Tendsto (fun t : ℝ => normalizedH (I * (t : ℂ)) / normalizedG (I * (t : ℂ))) atTop (𝓝 0) := by
  simp_rw [normalized_ratio_imag]
  simpa only [zero_mul] using (exp_neg_mul_atTop (a := 2 * π / 5) (by positivity)).mul
    tendsto_rrSeries_ratio

/-- `h(it)/g(it) ∼ e^{-2πt/5}` as `t → ∞` [Section 7.3]. -/
theorem tendsto_normalized_ratio_div_exp :
    Tendsto (fun t : ℝ => normalizedH (I * (t : ℂ)) / normalizedG (I * (t : ℂ)) /
      (Real.exp (-(2 * π / 5) * t) : ℂ)) atTop (𝓝 1) := by
  refine tendsto_rrSeries_ratio.congr fun t => ?_
  rw [normalized_ratio_imag,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

/-- Divide an annihilating row by `g(it)` and pass to the limit to kill its first
coefficient. Evaluating at `i` then kills the other, so the values span `ℂ²`. -/
private theorem rrVector_row_unique {a b : ℂ}
    (h : ∀ τ : ℍ, a * rrVector τ 0 + b * rrVector τ 1 = 0) : a = 0 ∧ b = 0 := by
  have hrow : (fun t : ℝ => a + b * (normalizedH (I * (t : ℂ)) / normalizedG (I * (t : ℂ))))
      =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hgt := (rrComponents_ne_zero_on_imag ht).1
    have ht' := h (imagPoint t ht)
    change a * normalizedG (I * (t : ℂ)) + b * normalizedH (I * (t : ℂ)) = 0 at ht'
    rw [← mul_div_assoc]
    calc
      a + b * normalizedH (I * (t : ℂ)) / normalizedG (I * (t : ℂ)) =
          (a * normalizedG (I * (t : ℂ)) + b * normalizedH (I * (t : ℂ))) /
            normalizedG (I * (t : ℂ)) := by rw [add_div, mul_div_cancel_right₀ _ hgt]
      _ = 0 := by rw [ht', zero_div]
  have ha : a = 0 := by
    have hlim := tendsto_const_nhds (x := a) |>.add (tendsto_const_nhds (x := b) |>.mul
      tendsto_normalized_ratio)
    rw [mul_zero, add_zero] at hlim
    exact tendsto_nhds_unique (hlim.congr' hrow) tendsto_const_nhds
  have hone : (0 : ℝ) < 1 := zero_lt_one
  have hb := h (imagPoint 1 hone)
  rw [ha, zero_mul, zero_add] at hb
  exact ⟨ha, (mul_eq_zero.mp hb).resolve_right (rrComponents_ne_zero_on_imag hone).2⟩

/-- The values of the normalized Rogers–Ramanujan vector span `ℂ²`. -/
theorem span_range_rrVector : Submodule.span ℂ (Set.range rrVector) = ⊤ := by
  by_contra h
  obtain ⟨f, hf, hker⟩ := (Submodule.span ℂ (Set.range rrVector)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr h)
  have hsplit (v : Fin 2 → ℂ) :
      f v = f (Pi.single 0 1) * v 0 + f (Pi.single 1 1) * v 1 := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    calc
      f v = f (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1) := congrArg f hv
      _ = _ := by simp [mul_comm]
  have hrow := rrVector_row_unique fun τ =>
    (hsplit (rrVector τ)).symm.trans (LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨τ, rfl⟩)))
  apply hf
  apply LinearMap.ext
  intro v
  rw [hsplit v, hrow.1, hrow.2]
  simp

/-- A matrix is determined by its action on the Rogers–Ramanujan vector. -/
theorem rrVector_matrix_unique {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ τ : ℍ, A *ᵥ rrVector τ = B *ᵥ rrVector τ) : A = B := by
  have hker : Submodule.span ℂ (Set.range rrVector) ≤
      LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h τ))
  rw [span_range_rrVector] at hker
  ext i j
  have hz := LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := Pi.single j (1 : ℂ))))
  have hAB : A *ᵥ Pi.single j (1 : ℂ) = B *ᵥ Pi.single j (1 : ℂ) := sub_eq_zero.mp hz
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hAB i

private theorem det_rrTMatrix_ne_zero : rrTMatrix.det ≠ 0 := by
  rw [det_fin_two]
  simp [rrTMatrix, rootOfUnity, exp_ne_zero]

private theorem det_rrSMatrix_ne_zero : rrSMatrix.det ≠ 0 := by
  have hsin : 0 < Real.sin (π / 5) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])
  have hdet : (Real.sin (2 * π / 5) * -Real.sin (2 * π / 5) -
      Real.sin (π / 5) * Real.sin (π / 5)) ≠ 0 := by
    have hs := mul_pos hsin hsin
    nlinarith [sq_nonneg (Real.sin (2 * π / 5))]
  have hscale : ((2 / Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (div_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rw [rrSMatrix, det_smul]
  refine mul_ne_zero (pow_ne_zero _ hscale) ?_
  rw [det_fin_two]
  simpa using ofReal_ne_zero.mpr hdet

private def rrTUnit : GL (Fin 2) ℂ := .mkOfDetNeZero rrTMatrix det_rrTMatrix_ne_zero

private def rrSUnit : GL (Fin 2) ℂ := .mkOfDetNeZero rrSMatrix det_rrSMatrix_ne_zero

private theorem coe_rrTUnit : (rrTUnit : Matrix (Fin 2) (Fin 2) ℂ) = rrTMatrix :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

private theorem coe_rrSUnit : (rrSUnit : Matrix (Fin 2) (Fin 2) ℂ) = rrSMatrix :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

private theorem rrVector_T (τ : ℍ) : rrVector (ModularGroup.T • τ) =
    (rrTUnit : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ := by
  have ht : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]
  simpa only [rrVector, ht, coe_rrTUnit] using rrVector_add_one (τ : ℂ)

private theorem rrVector_S (τ : ℍ) : rrVector (ModularGroup.S • τ) =
    (rrSUnit : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ := by
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ)
    rw [← neg_inv, neg_div, one_div]
  simpa only [rrVector, hs, coe_rrSUnit] using rrVector_neg_inv τ.2

/-- The matrices acting on the values of `rrVector` respect the group operations. -/
private def rrTransformers : Subgroup SL(2, ℤ) where
  carrier := {γ | ∃ A : GL (Fin 2) ℂ, ∀ τ : ℍ,
    rrVector (γ • τ) = (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ}
  one_mem' := ⟨1, fun τ => by rw [one_smul, GeneralLinearGroup.coe_one, one_mulVec]⟩
  mul_mem' := by
    rintro γ δ ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A * B, fun τ => by
      rw [mul_smul, hA, hB, GeneralLinearGroup.coe_mul, mulVec_mulVec]⟩
  inv_mem' := by
    rintro γ ⟨A, hA⟩
    refine ⟨A⁻¹, fun τ => ?_⟩
    have h := hA (γ⁻¹ • τ)
    rw [smul_inv_smul] at h
    rw [h, mulVec_mulVec, ← GeneralLinearGroup.coe_mul,
      inv_mul_cancel, GeneralLinearGroup.coe_one, one_mulVec]

private theorem mem_rrTransformers (γ : SL(2, ℤ)) : γ ∈ rrTransformers := by
  have hST : ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ⊆ rrTransformers := by
    intro δ hδ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact ⟨rrSUnit, rrVector_S⟩
    · exact ⟨rrTUnit, rrVector_T⟩
  have htop := (Subgroup.closure_le rrTransformers).mpr hST
  rw [SpecialLinearGroup.SL2Z_generators] at htop
  exact htop (Subgroup.mem_top γ)

/-- Each modular transformation has a unique matrix acting on the Rogers–Ramanujan vector. -/
theorem rrMatrix_existsUnique (γ : SL(2, ℤ)) :
    ∃! A : GL (Fin 2) ℂ, ∀ τ : ℍ,
      rrVector (γ • τ) = (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ := by
  obtain ⟨A, hA⟩ := mem_rrTransformers γ
  refine ⟨A, hA, fun B hB => ?_⟩
  exact Units.ext (rrVector_matrix_unique fun τ => (hB τ).symm.trans (hA τ))

private def rrActionMatrix (γ : SL(2, ℤ)) : GL (Fin 2) ℂ := (rrMatrix_existsUnique γ).exists.choose

private theorem rrActionMatrix_spec (γ : SL(2, ℤ)) (τ : ℍ) :
    rrVector (γ • τ) = (rrActionMatrix γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ :=
  (rrMatrix_existsUnique γ).exists.choose_spec τ

private theorem rrActionMatrix_unique (γ : SL(2, ℤ)) (A : GL (Fin 2) ℂ)
    (hA : ∀ τ : ℍ, rrVector (γ • τ) = (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVector τ) :
    (rrActionMatrix γ : Matrix (Fin 2) (Fin 2) ℂ) = A :=
  rrVector_matrix_unique fun τ => (rrActionMatrix_spec γ τ).symm.trans (hA τ)

private def rrRepresentation : SL(2, ℤ) →* GL (Fin 2) ℂ where
  toFun := rrActionMatrix
  map_one' := GeneralLinearGroup.ext fun i j =>
    congrFun (congrFun (rrActionMatrix_unique 1 1 fun τ => by
      rw [one_smul, GeneralLinearGroup.coe_one, one_mulVec]) i) j
  map_mul' γ δ := GeneralLinearGroup.ext fun i j =>
    congrFun (congrFun (rrActionMatrix_unique (γ * δ) (rrActionMatrix γ * rrActionMatrix δ)
      fun τ => by rw [mul_smul, rrActionMatrix_spec γ, rrActionMatrix_spec δ,
        GeneralLinearGroup.coe_mul, mulVec_mulVec]) i) j

/-- **Theorem 1.2.** There is a homomorphism `ρ : SL₂(ℤ) → GL₂(ℂ)` with `ρ(T) = D` and
`ρ(S) = 𝒮` for which `F` is a weakly holomorphic vector-valued modular function of weight zero,
with expansions in powers of `q^{1/60}`. -/
theorem rogersRamanujan_modular :
    ∃ ρ : SL(2, ℤ) →* GL (Fin 2) ℂ,
      (ρ ModularGroup.T : Matrix (Fin 2) (Fin 2) ℂ) = rrTMatrix ∧
      (ρ ModularGroup.S : Matrix (Fin 2) (Fin 2) ℂ) = rrSMatrix ∧
      IsWeaklyHolomorphicVectorModular 60 ρ rrVector := by
  exact ⟨rrRepresentation, (rrActionMatrix_unique _ rrTUnit rrVector_T).trans coe_rrTUnit,
    (rrActionMatrix_unique _ rrSUnit rrVector_S).trans coe_rrSUnit,
    ⟨mdifferentiable_rrVector, rrActionMatrix_spec, rrVector_expansion⟩⟩

end EulerianModularity
