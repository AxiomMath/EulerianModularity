/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.Lattice.Determinant
public import EulerianModularity.Lattice.EulerMaclaurin
public import EulerianModularity.Durfee.MeanSquare

/-!
# The determinant limit

The normalized determinants `K_{N,M}(a,b) = e^{-MNI} D_{N,M}(e^{2πia}, e^{2πib})` [(5.5)]
converge, as `N → ∞` with `M/N → t > 0`, uniformly on `[0,1]²` to `K_t(a,b)`
[Proposition 5.2]. The symmetry `K_{N,M}(a,b) = K_{M,N}(b,a)` [(5.6)] passes to the limit and
gives `K_t(a,b) = K_{1/t}(b,a)` and `J(t) = J(1/t)` [(5.7)].
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Filter Topology

/-- `K_{N,M}(a,b) = e^{-MNI} D_{N,M}(e^{2πia}, e^{2πib})` [(5.5)]. -/
@[expose] def normalizedDet (N M : ℕ) (a b : ℝ) : ℂ :=
  (Real.exp (-(M * N * profileIntegral)) : ℂ) *
    latticeDet N M (cexp (2 * π * I * a)) (cexp (2 * π * I * b))

/-- The symmetry (5.6). -/
theorem normalizedDet_swap (N M : ℕ) (a b : ℝ) : normalizedDet N M a b = normalizedDet M N b a := by
  simp only [normalizedDet, latticeDet_swap N M, mul_comm (M : ℝ) (N : ℝ)]

private theorem tendsto_height {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t)) :
    Tendsto M atTop atTop := by
  have hScale : Tendsto (fun n => (t / 2) * (N n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (half_pos ht)).2
      (tendsto_natCast_atTop_atTop.comp hN)
  have hReal : Tendsto (fun n => (M n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hScale
    filter_upwards [(tendsto_order.1 hMN).1 (t / 2) (by linarith), hN.eventually_gt_atTop 0]
      with n hn hpos
    exact le_of_lt ((lt_div_iff₀ (Nat.cast_pos.mpr hpos)).mp hn)
  exact tendsto_atTop.2 fun k => (hReal.eventually_ge_atTop (k : ℝ)).mono fun _ h => by
    exact_mod_cast h

private theorem uniform_comp_continuous {α β γ : Type*} [MetricSpace β] [ProperSpace β]
    [UniformSpace γ] {s : Set α} {F : ℕ → α → β} {f : α → β} {g : β → γ}
    (h : TendstoUniformlyOn F f atTop s) (hg : Continuous g)
    {c : β} {R : ℝ} (hf : ∀ x ∈ s, dist (f x) c ≤ R) :
    TendstoUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) atTop s := by
  apply (isCompact_closedBall (x := c) (r := R + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn |>.comp_tendstoUniformlyOn_eventually _ _ h
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n hn x hx
    rw [Metric.mem_closedBall]
    calc
      dist (F n x) c ≤ dist (F n x) (f x) + dist (f x) c := dist_triangle _ _ _
      _ ≤ R + 1 := by rw [dist_comm (F n x)]; linarith [hn x hx, hf x hx]
  · intro x hx
    exact Metric.mem_closedBall.mpr (by linarith [hf x hx])

private theorem uniform_pair {α β γ : Type*} [MetricSpace β] [MetricSpace γ]
    {s : Set α} {F : ℕ → α → β} {f : α → β} {G : ℕ → α → γ} {g : α → γ}
    (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s) :
    TendstoUniformlyOn (fun n x => (F n x, G n x)) (fun x => (f x, g x)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with n hn hm x hx
  exact max_lt (hn x hx) (hm x hx)

private theorem uniform_mul {α : Type*} {s : Set α} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s)
    {C D : ℝ} (hf : ∀ x ∈ s, |f x| ≤ C) (hg : ∀ x ∈ s, |g x| ≤ D) :
    TendstoUniformlyOn (fun n x => F n x * G n x) (fun x => f x * g x) atTop s :=
  uniform_comp_continuous (uniform_pair hF hG) (by fun_prop : Continuous
      (fun p : ℝ × ℝ => p.1 * p.2))
    (c := (0, 0)) (R := max C D) fun x hx => by
      simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff] using
        ⟨(hf x hx).trans (le_max_left C D), (hg x hx).trans (le_max_right C D)⟩

private def detExponent (N M : ℕ) (a : ℝ) : ℝ :=
  M * (∑ j ∈ Finset.range N, latticeProfile ((j + a) / N) - N * profileIntegral)

private theorem abs_bernoulliTwo_le {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliTwo a| ≤ 3 := by
  rcases ha with ⟨h₀, h₁⟩
  rw [bernoulliTwo_eq, abs_le]
  constructor <;> nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

private theorem uniform_det_exp {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t)) :
    TendstoUniformlyOn (fun n a => Real.exp (detExponent (N n) (M n) a))
      (fun a => Real.exp (-2 * Real.pi * t * bernoulliTwo a)) atTop (Set.Icc 0 1) := by
  refine uniform_comp_continuous (g := Real.exp) ?_ Real.continuous_exp (c := 0)
    (R := 6 * Real.pi * t) ?_
  · obtain ⟨C, hC⟩ := riemannSum_latticeProfile
    let r := fun n => (M n : ℝ) / N n
    have hInv : Tendsto (fun n => (N n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hr : Tendsto (fun n => |r n - t|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hMN.sub (tendsto_const_nhds (x := t))).abs
    have hTail : Tendsto (fun n => |C| * |r n * (N n : ℝ)⁻¹|) atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero] using tendsto_const_nhds (x := |C|) |>.mul (hMN.mul hInv).abs
    have hSmall : Tendsto (fun n => |C| * |r n * (N n : ℝ)⁻¹| + 6 * Real.pi * |r n - t|)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        hTail.add (tendsto_const_nhds (x := 6 * Real.pi) |>.mul hr)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hN.eventually_gt_atTop 0, hSmall.eventually_lt_const hε] with n hn hsmall a ha
    have hrow := hC (N n) hn a ha
    have hm : 0 ≤ (M n : ℝ) := Nat.cast_nonneg _
    have hdiff : detExponent (N n) (M n) a - (-2 * Real.pi * t * bernoulliTwo a) =
        (M n : ℝ) * (∑ j ∈ Finset.range (N n), latticeProfile ((j + a) / N n) -
          (N n * profileIntegral - 2 * Real.pi / N n * bernoulliTwo a)) +
          (-2 * Real.pi) * (r n - t) * bernoulliTwo a := by
      dsimp [detExponent, r]
      ring
    rw [dist_comm, Real.dist_eq, hdiff]
    calc
      |(M n : ℝ) * _ + (-2 * Real.pi) * (r n - t) * bernoulliTwo a| ≤
          (M n : ℝ) * (C / (N n : ℝ) ^ 2) + (2 * Real.pi * |r n - t|) * 3 := by
        refine (abs_add_le ..).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hm]
          exact mul_le_mul_of_nonneg_left hrow hm
        · rw [abs_mul, abs_mul, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          exact mul_le_mul_of_nonneg_left (abs_bernoulliTwo_le ha) (by positivity)
      _ ≤ |C| * |r n * (N n : ℝ)⁻¹| + 6 * Real.pi * |r n - t| := by
        have he : (M n : ℝ) * (C / (N n : ℝ) ^ 2) = C * (r n * (N n : ℝ)⁻¹) := by
          dsimp [r]; ring
        rw [he, ← abs_mul]
        linarith [le_abs_self (C * (r n * (N n : ℝ)⁻¹))]
      _ < ε := hsmall
  · intro a ha
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos ht]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (abs_bernoulliTwo_le ha)
        (show 0 ≤ Real.pi * t by positivity)]

private theorem latticeProfile_linear {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → |latticeProfile x - 2 * Real.pi * x| ≤ ε * |x| := by
  have hd : HasDerivAt latticeProfile (2 * Real.pi) 0 := by
    have h := ((contDiff_latticeProfile.differentiable (by simp)) (0 : ℝ)).hasDerivAt
    simpa [deriv_latticeProfile] using h
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 (hd.isLittleO.bound hε)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx' := h (show x ∈ Metric.ball 0 δ by simpa [Real.dist_eq] using hx)
  simpa only [Set.mem_ofPred_eq, latticeProfile_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    mul_comm x (2 * Real.pi)] using hx'

private theorem latticeProfile_lower_bound :
    ∃ c > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, c * min x (1 - x) ≤ latticeProfile x := by
  obtain ⟨δ, hδ, hsmall⟩ := latticeProfile_linear Real.pi_pos
  let d := min (δ / 2) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₂ : d ≤ 1 / 2 := min_le_right ..
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hd₂)
    contDiff_latticeProfile.continuous.continuousOn
  have hz₀ : 0 < z := hd.trans_le hz.1
  have hz₁ : z < 1 := hz.2.trans_lt (by norm_num)
  have hp : 0 < latticeProfile z := by
    unfold latticeProfile
    exact mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hz₀)
      (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hz₁)])))
  let c := min Real.pi (latticeProfile z)
  have hc : 0 ≤ c := (lt_min Real.pi_pos hp).le
  refine ⟨c, lt_min Real.pi_pos hp, ?_⟩
  have half : ∀ x ∈ Set.Icc (0 : ℝ) (1/2), c * x ≤ latticeProfile x := by
    intro x hx
    by_cases hxd : x < d
    · have he := hsmall x (by
        rw [abs_of_nonneg hx.1]
        exact hxd.trans_le ((min_le_left .. : d ≤ δ / 2).trans (by linarith)))
      rw [abs_of_nonneg hx.1, abs_le] at he
      have hcx : c * x ≤ Real.pi * x := mul_le_mul_of_nonneg_right (min_le_left ..) hx.1
      linarith [he.1]
    · have hm := hmin (show x ∈ Set.Icc d (1/2) from ⟨le_of_not_gt hxd, hx.2⟩)
      exact (mul_le_of_le_one_right hc (hx.2.trans (by norm_num))).trans
          ((min_le_right ..).trans hm)
  intro x hx
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    exact half x ⟨hx.1, h⟩
  · rw [min_eq_right (by linarith), ← latticeProfile_one_sub x]
    exact half (1-x) ⟨by linarith [hx.2], by linarith⟩

private theorem uniform_scaled_profile {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t))
    (j : ℕ) : TendstoUniformlyOn
      (fun n a => (M n : ℝ) * latticeProfile ((j + a) / N n))
      (fun a => 2 * Real.pi * t * (j + a)) atTop (Set.Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let A : ℝ := j + 1
  let B : ℝ := t + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨δ, hδ, hlin⟩ := latticeProfile_linear (show 0 < ε / (3 * B * A) by positivity)
  have hNreal := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN
  have hr : Tendsto (fun n => |(M n : ℝ) / N n - t|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hMN.sub (tendsto_const_nhds (x := t))).abs
  filter_upwards [hN.eventually_gt_atTop 0, hNreal.eventually_gt_atTop (A / δ),
    hMN.eventually_lt_const (show t < B by dsimp [B]; linarith),
    hr.eventually_lt_const (show 0 < ε / (6 * Real.pi * A) by positivity)]
    with n hn hnlarge hm hrn a ha
  have hn₀ : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
  have hm₀ : 0 ≤ (M n : ℝ) := Nat.cast_nonneg _
  have hj₀ : 0 ≤ (j : ℝ) + a := add_nonneg (Nat.cast_nonneg _) ha.1
  have hj₁ : (j : ℝ) + a ≤ A := by dsimp [A]; linarith [ha.2]
  let x : ℝ := (j + a) / N n
  have hx₀ : 0 ≤ x := div_nonneg hj₀ hn₀.le
  have hxδ : |x| < δ := by
    rw [abs_of_nonneg hx₀]
    exact (div_lt_iff₀ hn₀).2 (hj₁.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hnlarge))
  have hlin' := hlin x hxδ
  rw [abs_of_nonneg hx₀] at hlin'
  have hdiff : (M n : ℝ) * latticeProfile x - 2 * Real.pi * t * (j + a) =
      (M n : ℝ) * (latticeProfile x - 2 * Real.pi * x) +
        (2 * Real.pi) * ((M n : ℝ) / N n - t) * (j + a) := by dsimp [x]; ring
  have hFirst : (M n : ℝ) * (ε / (3 * B * A) * x) ≤ ε / 3 := by
    have h₁ := mul_le_mul hm.le hj₁ hj₀ hB.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ε / (3 * B * A) by positivity)
    convert h₂ using 1 <;> (try dsimp [x]) <;> field_simp
  have hSecond : 2 * Real.pi * |(M n : ℝ) / N n - t| * ((j : ℝ) + a) ≤ ε / 3 := by
    have h₁ := mul_le_mul hrn.le hj₁ hj₀ (show 0 ≤ ε / (6 * Real.pi * A) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * Real.pi by positivity)
    convert h₂ using 1 <;> field_simp
    ring
  rw [dist_comm, Real.dist_eq, hdiff]
  refine lt_of_le_of_lt ((abs_add_le ..).trans (add_le_add ?_ ?_))
    (show ε / 3 + ε / 3 < ε by linarith)
  · rw [abs_mul, abs_of_nonneg hm₀]
    exact (mul_le_mul_of_nonneg_left hlin' hm₀).trans hFirst
  · rw [abs_mul, abs_mul, abs_of_nonneg hj₀, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact hSecond

private theorem abs_prod_range_le {u v : ℕ → ℝ} (hu : Summable u) (hu₀ : ∀ j, 0 ≤ u j)
    (hv : ∀ j, |v j - 1| ≤ u j) (k : ℕ) :
    |∏ j ∈ Finset.range k, v j| ≤ Real.exp (∑' j, u j) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ Finset.range k, Real.exp (u j) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      have h := abs_add_le (v j - 1) (1 : ℝ)
      rw [sub_add_cancel, abs_one] at h
      linarith [hv j, Real.add_one_le_exp (u j)]
    _ = Real.exp (∑ j ∈ Finset.range k, u j) := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hu.sum_le_tsum _ (fun j _ => hu₀ j))

private theorem abs_prod_range_sub_le {u v : ℕ → ℝ} (hu : Summable u)
    (hu₀ : ∀ j, 0 ≤ u j) (hv : ∀ j, |v j - 1| ≤ u j) {l k : ℕ} (hlk : l ≤ k) :
    |(∏ j ∈ Finset.range k, v j) - (∏ j ∈ Finset.range l, v j)| ≤
      Real.exp (∑' j, u j) * ((∑' j, u j) - ∑ j ∈ Finset.range l, u j) := by
  have hsum (k : ℕ) : (∑ j ∈ Finset.range k, u j) ≤ ∑' j, u j :=
    hu.sum_le_tsum _ (fun j _ => hu₀ j)
  suffices h : |(∏ j ∈ Finset.range k, v j) - (∏ j ∈ Finset.range l, v j)| ≤
      Real.exp (∑' j, u j) * ((∑ j ∈ Finset.range k, u j) - ∑ j ∈ Finset.range l, u j) from
    h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hsum k) _) (by positivity))
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set P := ∏ j ∈ Finset.range k, v j
    set Q := ∏ j ∈ Finset.range l, v j
    have he : P * v k - Q = (P - Q) + P * (v k - 1) := by ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul (abs_prod_range_le hu hu₀ hv k) (hv k) (abs_nonneg _) (by positivity)
    linarith

private theorem uniform_prod_fixed {α : Type*} {s : Set α} {F : ℕ → ℕ → α → ℝ}
    {g : ℕ → α → ℝ} {u : ℕ → ℝ} (hu : Summable u) (hu₀ : ∀ j, 0 ≤ u j)
    (hg : ∀ j x, x ∈ s → |g j x - 1| ≤ u j)
    (h : ∀ j, TendstoUniformlyOn (fun n x => F n j x) (g j) atTop s) (l : ℕ) :
    TendstoUniformlyOn (fun n x => ∏ j ∈ Finset.range l, F n j x)
      (fun x => ∏ j ∈ Finset.range l, g j x) atTop s := by
  induction l with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty] using
      (show TendstoUniformlyOn (fun _ : ℕ => fun _ : α => (1 : ℝ)) (fun _ => 1) atTop s from by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; exact Eventually.of_forall fun _ _ _ =>
            by simpa)
  | succ l ih =>
    simp only [Finset.prod_range_succ]
    apply uniform_mul ih (h l) (C := Real.exp (∑' j, u j)) (D := u l + 1)
    · exact fun x hx => abs_prod_range_le hu hu₀ (fun j => hg j x hx) l
    · intro x hx
      have he := abs_add_le (g l x - 1) (1 : ℝ)
      rw [sub_add_cancel, abs_one] at he
      linarith [hg l x hx]

/-- Truncate both products at the same length. The absolute truncation error is
controlled by a summable majorant, even when one of the retained factors is zero. -/
private theorem uniform_prod_summable {α : Type*} {s : Set α} {F : ℕ → ℕ → α → ℝ}
    {g : ℕ → α → ℝ} {G : α → ℝ} {u : ℕ → ℝ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hu : Summable u) (hu₀ : ∀ j, 0 ≤ u j)
    (hF : ∀ᶠ n in atTop, ∀ j x, x ∈ s → |F n j x - 1| ≤ u j)
    (hg : ∀ j x, x ∈ s → |g j x - 1| ≤ u j)
    (h : ∀ j, TendstoUniformlyOn (fun n x => F n j x) (g j) atTop s)
    (hG : ∀ x ∈ s, Tendsto (fun l => ∏ j ∈ Finset.range l, g j x) atTop (𝓝 (G x))) :
    TendstoUniformlyOn (fun n x => ∏ j ∈ Finset.range (N n), F n j x) G atTop s := by
  let T := ∑' j, u j
  let E := Real.exp T
  let B := fun l => E * (T - ∑ j ∈ Finset.range l, u j)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hs : Tendsto (fun l => ∑ j ∈ Finset.range l, u j) atTop (𝓝 T) := hu.hasSum.tendsto_sum_nat
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := E)).mul ((tendsto_const_nhds (x := T)).sub hs)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨l, hl⟩ := (hB.eventually_lt_const (show 0 < ε / 3 by linarith)).exists
  have hTail x (hx : x ∈ s) : dist (G x) (∏ j ∈ Finset.range l, g j x) ≤ B l := by
    apply le_of_tendsto ((hG x hx).dist (tendsto_const_nhds (x := ∏ j ∈ Finset.range l, g j x)))
    filter_upwards [eventually_ge_atTop l] with k hk
    rw [Real.dist_eq]
    exact abs_prod_range_sub_le hu hu₀ (fun j => hg j x hx) hk
  have hf := Metric.tendstoUniformlyOn_iff.mp (uniform_prod_fixed hu hu₀ hg h l)
    (ε / 3) (by linarith)
  filter_upwards [hN.eventually_ge_atTop l, hf, hF] with n hn hf' hFn x hx
  have hTail' : dist (∏ j ∈ Finset.range l, F n j x) (∏ j ∈ Finset.range (N n), F n j x) ≤ B l := by
    rw [dist_comm, Real.dist_eq]
    exact abs_prod_range_sub_le hu hu₀ (fun j => hFn j x hx) hn
  calc
    _ ≤ dist (G x) (∏ j ∈ Finset.range l, g j x) +
        (dist (∏ j ∈ Finset.range l, g j x) (∏ j ∈ Finset.range l, F n j x) +
          dist (∏ j ∈ Finset.range l, F n j x) (∏ j ∈ Finset.range (N n), F n j x)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith [hTail x hx, hTail', hf' x hx]

private abbrev twists := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def unitTwist (b : ℝ) : ℂ := cexp (2 * π * I * b)

private theorem norm_unitTwist (b : ℝ) : ‖unitTwist b‖ = 1 := by
  unfold unitTwist
  rw [show 2 * π * I * (b : ℂ) = ((2 * Real.pi * b : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private def edgeFactor (b x : ℝ) : ℝ := ‖1 - unitTwist b * (Real.exp (-x) : ℂ)‖ ^ 2

private theorem abs_edgeFactor_sub_one (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |edgeFactor b x - 1| ≤ 3 * Real.exp (-x) := by
  let r := Real.exp (-x)
  let z : ℂ := unitTwist b * (r : ℂ)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hx)
  have hz : ‖z‖ = r := by simp [z, norm_unitTwist, Real.norm_eq_abs, abs_of_nonneg hr₀]
  have hd : |‖1 - z‖ - 1| ≤ r := by
    have h : (1 : ℂ) - z - 1 = -z := by ring
    simpa only [norm_one, h, norm_neg, hz] using abs_norm_sub_norm_le (1 - z) (1 : ℂ)
  have hs : ‖1 - z‖ + 1 ≤ 3 := by
    have h := norm_sub_le (1 : ℂ) z
    rw [norm_one, hz] at h
    linarith
  change |‖1 - z‖ ^ 2 - 1| ≤ 3 * r
  rw [show ‖1 - z‖ ^ 2 - 1 = (‖1 - z‖ - 1) * (‖1 - z‖ + 1) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖1 - z‖ + 1)]
  exact (mul_le_mul hd hs (by positivity) (by positivity)).trans_eq (mul_comm _ _)

/-- Pair the rows at equal distances from the two ends. Each half is padded by ones
past its midpoint, so the product of pairs is the original finite row product. -/
private def endpointPair (N M j : ℕ) (p : ℝ × ℝ) : ℝ :=
  (if j < N / 2 then edgeFactor p.2 (M * latticeProfile ((j + p.1) / N)) else 1) *
    (if j < N - N / 2 then edgeFactor p.2 (M * latticeProfile ((j + (1 - p.1)) / N)) else 1)

private def limitPair (t : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  edgeFactor p.2 (2 * Real.pi * t * (j + p.1)) *
    edgeFactor p.2 (2 * Real.pi * t * (j + (1 - p.1)))

private def jacobiNormSq (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖jacobiL (Real.exp (-2 * π * t))
    ((Real.exp (-2 * π * t * (p.1 - 1 / 2)) : ℂ) * unitTwist p.2)‖ ^ 2

private theorem prod_endpointPair_eq {N M : ℕ} (hN : 0 < N) (p : ℝ × ℝ) :
    (∏ j ∈ Finset.range N, endpointPair N M j p) =
      ∏ j ∈ Finset.range N, edgeFactor p.2 (M * latticeProfile ((j + p.1) / N)) := by
  let L := N / 2
  let R := N - L
  let f := fun j : ℕ => edgeFactor p.2 (M * latticeProfile ((j + p.1) / N))
  let g := fun j : ℕ => edgeFactor p.2 (M * latticeProfile ((j + (1 - p.1)) / N))
  have hL : L ≤ N := Nat.div_le_self ..
  have hR : R ≤ N := Nat.sub_le ..
  have hLR : L + R = N := Nat.add_sub_of_le hL
  have hpad (K : ℕ) (hK : K ≤ N) (F : ℕ → ℝ) :
      (∏ j ∈ Finset.range N, if j < K then F j else 1) = ∏ j ∈ Finset.range K, F j := by
    rw [← Finset.prod_subset (Finset.range_mono hK) (f := fun j => if j < K then F j else 1)]
    · exact Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.2 h))
  change (∏ j ∈ Finset.range N, (if j < L then f j else 1) * (if j < R then g j else 1)) = _
  rw [Finset.prod_mul_distrib, hpad L hL, hpad R hR]
  change _ = ∏ j ∈ Finset.range N, f j
  rw [← hLR, Finset.prod_range_add, ← Finset.prod_range_reflect (fun j => f (L + j)) R]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hjR := Finset.mem_range.1 hj
  have hNat : L + (R - 1 - j) + (j + 1) = N := by omega
  have hReal : ((L + (R - 1 - j) : ℕ) : ℝ) + ((j : ℝ) + 1) = N := by exact_mod_cast hNat
  dsimp [f, g]
  rw [← latticeProfile_one_sub ((j + (1 - p.1)) / (N : ℝ))]
  congr 3
  have hN₀ : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  push_cast at hReal ⊢
  field_simp
  linarith

private theorem uniform_edgeFactor {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t))
    (j : ℕ) (a : ℝ × ℝ → ℝ) (ha : ∀ p ∈ twists, a p ∈ Set.Icc (0 : ℝ) 1) :
    TendstoUniformlyOn (fun n p => edgeFactor p.2 (M n * latticeProfile ((j + a p) / N n)))
      (fun p => edgeFactor p.2 (2 * Real.pi * t * (j + a p))) atTop twists := by
  have h := ((uniform_scaled_profile ht hN hMN j).comp a).mono ha
  have hb : TendstoUniformlyOn (fun _ : ℕ => fun p : ℝ × ℝ => p.2) Prod.snd atTop twists := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ p _ => by simpa
  have hc : Continuous (fun p : ℝ × ℝ => edgeFactor p.1 p.2) := by
    unfold edgeFactor unitTwist
    fun_prop
  refine uniform_comp_continuous (uniform_pair hb h) hc (c := (0, 0))
    (R := max 1 (2 * Real.pi * t * (j + 1))) ?_
  intro p hp
  have hA := ha p hp
  have hb' : p.2 ∈ Set.Icc (0 : ℝ) 1 := hp.2
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  constructor
  · exact (by simpa [abs_of_nonneg hb'.1] using hb'.2 : |p.2| ≤ 1).trans (le_max_left _ _)
  · change |2 * Real.pi * t * ((j : ℝ) + a p)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) hA.1))]
    exact (mul_le_mul_of_nonneg_left (by linarith [hA.2]) (by positivity)).trans (le_max_right _ _)

private theorem abs_edgeFactor_le_four (b : ℝ) {x : ℝ} (hx : 0 ≤ x) : |edgeFactor b x| ≤ 4 := by
  have h := abs_add_le (edgeFactor b x - 1) (1 : ℝ)
  rw [sub_add_cancel, abs_one] at h
  have h₁ := abs_edgeFactor_sub_one b hx
  have h₂ := Real.exp_le_one_iff.2 (neg_nonpos.mpr hx)
  linarith

private theorem uniform_endpointPair {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t))
    (j : ℕ) : TendstoUniformlyOn (fun n => endpointPair (N n) (M n) j) (limitPair t j)
      atTop twists := by
  have ha (p : ℝ × ℝ) (hp : p ∈ twists) : 1 - p.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hp.1.2, by linarith [hp.1.1]⟩
  have hL := uniform_edgeFactor ht hN hMN j Prod.fst (fun _ hp => hp.1)
  have hR := uniform_edgeFactor ht hN hMN j (fun p => 1 - p.1) ha
  have hprod := uniform_mul hL hR
    (fun p hp => abs_edgeFactor_le_four p.2 (mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) hp.1.1)))
    (fun p hp => abs_edgeFactor_le_four p.2 (mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) (ha p hp).1)))
  apply hprod.congr
  filter_upwards [hN.eventually_ge_atTop (2 * (j + 1))] with n hn p _
  have h₁ : j < N n / 2 := by omega
  have h₂ : j < N n - N n / 2 := by omega
  simp [endpointPair, h₁, h₂]

private theorem abs_endpointPair_sub_one {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hlower : ∀ a ∈ Set.Icc (0 : ℝ) 1, c * min a (1 - a) ≤ latticeProfile a)
    {N M : ℕ} (hN : 0 < N) (hMN : t / 2 ≤ (M : ℝ) / N) (j : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ twists) : |endpointPair N M j p - 1| ≤ 15 * Real.exp (-(c * t / 2)) ^ j := by
  let R := N - N / 2
  let d := c * t / 2
  let q := Real.exp (-d)
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM₀ : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hq₀ : 0 ≤ q ^ j := by dsimp [q]; positivity
  have hedge (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hj : j < R) :
      |edgeFactor p.2 (M * latticeProfile ((j + a) / N)) - 1| ≤ 3 * q ^ j ∧
      |edgeFactor p.2 (M * latticeProfile ((j + a) / N))| ≤ 4 := by
    let x : ℝ := (j + a) / N
    have hjN : j + j + 1 ≤ N := by dsimp [R] at hj; omega
    have hjN' : (j : ℝ) + j + 1 ≤ N := by exact_mod_cast hjN
    have hxl : (j : ℝ) / N ≤ x := by
      exact (div_le_div_iff_of_pos_right hN₀).mpr (by linarith [ha.1])
    have hxr : (j : ℝ) / N ≤ 1 - x := by
      rw [le_sub_iff_add_le]
      dsimp [x]
      rw [← add_div, div_le_iff₀ hN₀]
      linarith [ha.2]
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_nonneg hj₀ hN₀.le).trans hxl,
      sub_nonneg.mp ((div_nonneg hj₀ hN₀.le).trans hxr)⟩
    have h₁ := (mul_le_mul_of_nonneg_left (le_min hxl hxr) hc.le).trans (hlower x hx)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hM₀
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hc.le) hj₀
    have hEq : (M : ℝ) * (c * ((j : ℝ) / N)) = c * ((M : ℝ) / N) * j := by ring
    rw [hEq] at h₂
    have hbound : d * j ≤ (M : ℝ) * latticeProfile x := by
      apply le_trans _ h₂
      convert h₃ using 1
      dsimp [d]
      ring
    have hnon : 0 ≤ (M : ℝ) * latticeProfile x
        := (by dsimp [d]; positivity : 0 ≤ d * j).trans hbound
    have hexp : Real.exp (-((M : ℝ) * latticeProfile x)) ≤ q ^ j := by
      dsimp [q]
      rw [← Real.exp_nat_mul, show (j : ℝ) * -d = -(d * j) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hbound)
    exact ⟨(abs_edgeFactor_sub_one _ hnon).trans (by linarith), abs_edgeFactor_le_four _ hnon⟩
  have hP (K : ℕ) (hK : K ≤ R) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      |(if j < K then edgeFactor p.2 (M * latticeProfile ((j + a) / N)) else 1) - 1| ≤ 3 * q ^ j ∧
      |(if j < K then edgeFactor p.2 (M * latticeProfile ((j + a) / N)) else 1)| ≤ 4 := by
    by_cases hj : j < K
    · simpa only [ite_eq_left hj] using hedge a ha (hj.trans_le hK)
    · simp only [ite_eq_right hj, sub_self, abs_zero, abs_one]
      exact ⟨by linarith, by norm_num⟩
  have hL : N / 2 ≤ R := by dsimp [R]; omega
  have hA : 1 - p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.1.2, by linarith [hp.1.1]⟩
  let F := if j < N / 2 then edgeFactor p.2 (M * latticeProfile ((j + p.1) / N)) else 1
  let G := if j < R then edgeFactor p.2 (M * latticeProfile ((j + (1 - p.1)) / N)) else 1
  obtain ⟨hF, hF'⟩ := hP (N / 2) hL p.1 hp.1
  have hG := (hP R le_rfl (1 - p.1) hA).1
  change |F * G - 1| ≤ 15 * q ^ j
  rw [show F * G - 1 = F * (G - 1) + (F - 1) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hm := mul_le_mul hF' hG (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith

private theorem norm_sub_inv_twist (b r : ℝ) :
    ‖1 - (unitTwist b)⁻¹ * (r : ℂ)‖ = ‖1 - unitTwist b * (r : ℂ)‖ := by
  rw [Complex.inv_eq_conj (norm_unitTwist b)]
  simpa only [map_sub, map_one, map_mul, Complex.conj_ofReal] using
    Complex.norm_conj (1 - unitTwist b * (r : ℂ))

private theorem tendsto_prod_limitPair {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    Tendsto (fun l => ∏ j ∈ Finset.range l, limitPair t j p) atTop (𝓝 (jacobiNormSq t p)) := by
  let q := Real.exp (-2 * π * t)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [mul_pos Real.pi_pos ht])
  have hY : unitTwist p.2 ≠ 0 := by unfold unitTwist; exact Complex.exp_ne_zero _
  have hq (s : ℝ) : q ^ s = Real.exp (-(2 * Real.pi * t * s)) := by
    rw [Real.rpow_def_of_pos hq₀]
    dsimp [q]
    rw [Real.log_exp]
    congr 1
    ring
  have h := ((tendsto_prod_jacobiL hq₀ hq₁ p.1 hY).norm.pow 2)
  have hlim : jacobiNormSq t p = ‖jacobiL q ((q ^ (p.1 - 1 / 2) : ℝ) * unitTwist p.2)‖ ^ 2 := by
    rw [hq]
    unfold jacobiNormSq
    dsimp [q]
    rw [show -2 * Real.pi * t * (p.1 - 1 / 2) = -(2 * Real.pi * t * (p.1 - 1 / 2)) by ring]
  rw [hlim]
  apply h.congr
  intro l
  rw [norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_mul, norm_sub_inv_twist, mul_pow, hq, hq]
  unfold limitPair edgeFactor
  rw [show (j : ℝ) + 1 - p.1 = j + (1 - p.1) by ring]

private theorem uniform_row_product {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t)) :
    (∃ C : ℝ, ∀ p ∈ twists, |jacobiNormSq t p| ≤ C) ∧
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) => ∏ j ∈ Finset.range (N n),
      edgeFactor p.2 (M n * latticeProfile ((j + p.1) / N n))) (jacobiNormSq t) atTop twists := by
  obtain ⟨c, hc, hlower⟩ := latticeProfile_lower_bound
  let q := Real.exp (-(c * t / 2))
  let u := fun j : ℕ => 15 * q ^ j
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hc ht])
  have hu : Summable u := (summable_geometric_of_lt_one hq₀.le hq₁).mul_left 15
  have hu₀ : ∀ j, 0 ≤ u j := fun j => mul_nonneg (by norm_num) (pow_nonneg hq₀.le j)
  have hF : ∀ᶠ n in atTop, ∀ j p, p ∈ twists → |endpointPair (N n) (M n) j p - 1| ≤ u j := by
    filter_upwards [hN.eventually_gt_atTop 0, (tendsto_order.1 hMN).1 (t / 2) (by linarith)]
      with n hn hm j p hp
    exact abs_endpointPair_sub_one ht hc hlower hn hm.le j hp
  have h := uniform_endpointPair ht hN hMN
  have hg (j : ℕ) (p : ℝ × ℝ) (hp : p ∈ twists) : |limitPair t j p - 1| ≤ u j :=
    le_of_tendsto (((h j).tendsto_at hp).sub tendsto_const_nhds |>.abs)
      (hF.mono fun n hn => hn j p hp)
  refine ⟨⟨Real.exp (∑' j, u j), ?_⟩, ?_⟩
  · intro p hp
    exact le_of_tendsto (tendsto_prod_limitPair ht p).abs
      (Eventually.of_forall fun k => abs_prod_range_le hu hu₀ (fun j => hg j p hp) k)
  · apply (uniform_prod_summable hN hu hu₀ hF hg h (fun p _ => tendsto_prod_limitPair ht p)).congr
    exact (hN.eventually_gt_atTop 0).mono fun _ hn p _ => prod_endpointPair_eq hn p

/-- **Proposition 5.2.** As `N → ∞` with `M/N → t > 0`, `K_{N,M} → K_t` uniformly on `[0,1]²`. -/
theorem tendstoUniformlyOn_normalizedDet {t : ℝ} (ht : 0 < t) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hMN : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 t)) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) => normalizedDet (N n) (M n) p.1 p.2)
      (fun p => (kernelK t p.1 p.2 : ℂ)) atTop (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨⟨C, hC⟩, hProd⟩ := uniform_row_product ht hN hMN
  have hExp := ((uniform_det_exp ht hN hMN).comp Prod.fst).mono
    (show twists ⊆ Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1 from fun _ hp => hp.1)
  have hBound (p : ℝ × ℝ) (hp : p ∈ twists) :
      |Real.exp (-2 * π * t * bernoulliTwo p.1)| ≤ Real.exp (6 * π * t) := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h := (abs_le.mp (abs_bernoulliTwo_le hp.1)).1
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi * t by positivity)
    linarith
  have hReal := uniform_mul hExp hProd hBound hC
  have hComplex := Complex.isometry_ofReal.uniformContinuous.comp_tendstoUniformlyOn hReal
  change TendstoUniformlyOn _ (fun p => (kernelK t p.1 p.2 : ℂ)) atTop twists at hComplex
  apply hComplex.congr
  filter_upwards [hN.eventually_gt_atTop 0, (tendsto_height ht hN hMN).eventually_gt_atTop 0]
    with n hn hm p _
  simp only [Function.comp_apply, detExponent, edgeFactor, unitTwist, normalizedDet,
    latticeDet_eq_rows hn hm, ← Complex.ofReal_mul]
  rw [← mul_assoc, ← Real.exp_add]
  congr 3
  ring

private theorem tendsto_ceil_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (⌈t * (n : ℝ)⌉₊ : ℝ) / n) atTop (𝓝 t) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUpper : Tendsto (fun n : ℕ => t + (n : ℝ)⁻¹) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hInv
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro s hs
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hs.trans_le ((le_div_iff₀ (Nat.cast_pos.mpr hn)).2 (Nat.le_ceil _))
  · intro s hs
    filter_upwards [(tendsto_order.1 hUpper).2 s hs, eventually_gt_atTop (0 : ℕ)] with n hu hn
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply lt_trans _ hu
    apply (div_lt_iff₀ hpos).2
    rw [add_mul, inv_mul_cancel₀ hpos.ne']
    exact Nat.ceil_lt_add_one (mul_nonneg ht.le hpos.le)

/-- **Proposition 5.2, (5.7), first identity.** `K_t(a,b) = K_{1/t}(b,a)`. -/
theorem kernelK_inv {t : ℝ} (ht : 0 < t) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : kernelK t a b = kernelK t⁻¹ b a := by
  let M : ℕ → ℕ := fun n => ⌈t * (n : ℝ)⌉₊
  have hMN : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 t) := tendsto_ceil_ratio ht
  have hM := tendsto_height (N := id) ht tendsto_id hMN
  have hNM : Tendsto (fun n : ℕ => (n : ℝ) / M n) atTop (𝓝 t⁻¹) := by
    simpa only [inv_div] using hMN.inv₀ ht.ne'
  have h₁ := (tendstoUniformlyOn_normalizedDet (N := id) ht tendsto_id hMN).tendsto_at
    (x := (a, b)) ⟨ha, hb⟩
  have h₂ := (tendstoUniformlyOn_normalizedDet (M := id) (inv_pos.mpr ht) hM hNM).tendsto_at
    (x := (b, a)) ⟨hb, ha⟩
  apply Complex.ofReal_inj.mp
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (normalizedDet_swap n (M n) a b).symm)

private theorem continuousOn_kernelK {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun p : ℝ × ℝ => kernelK t p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let M : ℕ → ℕ := fun n => ⌈t * (n : ℝ)⌉₊
  have hMN : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 t) := tendsto_ceil_ratio ht
  have hM := tendsto_height (N := id) ht tendsto_id hMN
  have hc := (tendstoUniformlyOn_normalizedDet (N := id) ht tendsto_id hMN).continuousOn
  have hRows : ∀ᶠ n in atTop, ContinuousOn (fun p : ℝ × ℝ => normalizedDet n (M n) p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hM.eventually_gt_atTop 0] with n hn hm
    simp only [normalizedDet, latticeDet_eq_rows hn hm]
    apply Continuous.continuousOn
    have hProfile : Continuous latticeProfile := contDiff_latticeProfile.continuous
    fun_prop
  simpa only [Function.comp_def, Complex.ofReal_re] using
    Complex.continuous_re.continuousOn.comp (hc hRows.frequently) (Set.mapsTo_univ _ _)

/-- **Proposition 5.2, (5.7), second identity.** `J(t) = J(1/t)`. -/
theorem meanSquareJ_inv {t : ℝ} (ht : 0 < t) : meanSquareJ t = meanSquareJ t⁻¹ := by
  open MeasureTheory in
  unfold meanSquareJ
  simp only [intervalIntegral.integral_of_le (μ
      := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)]
  have hInt : MeasureTheory.Integrable (fun p : ℝ × ℝ => kernelK t⁻¹ p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc 0 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 1))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (continuousOn_kernelK (inv_pos.mpr ht))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine (MeasureTheory.integral_congr_ae ?_).trans
    (MeasureTheory.integral_integral_swap hInt).symm
  filter_upwards [MeasureTheory.ae_restrict_mem (s
      := Set.Ioc (0 : ℝ) 1) (by measurability)] with a ha
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem (s
      := Set.Ioc (0 : ℝ) 1) (by measurability)] with b hb
  exact kernelK_inv ht (Set.Ioc_subset_Icc_self ha) (Set.Ioc_subset_Icc_self hb)

end EulerianModularity
