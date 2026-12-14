/-
Assembled by AxiomProver.
-/
module

public import EulerianModularity.QSeries.Defs

/-! # Dyson's rank series and the Durfee specialization -/

public noncomputable section

namespace EulerianModularity

/-- The finite two-parameter `q`-Pochhammer symbol `(z;q)_n`. -/
def qPochhammerWith {R : Type*} [CommRing R] (z q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (1 - z * q ^ j)

/-- The specialization `(q;q)_n = (q)_n`. -/
@[simp] theorem qPochhammerWith_self {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammerWith q q n = qPochhammer q n := by
  simp [qPochhammerWith, qPochhammer, pow_succ']

/-- Dyson's rank series `R(w;q)`, equation (1.10), defined as a `tsum`. -/
def dysonRankSeries (w q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammerWith (w * q) q n * qPochhammerWith (w⁻¹ * q) q n)

/-- At `w = 1`, Dyson's rank series is the Durfee square series. -/
@[simp] theorem dysonRankSeries_one (q : ℂ) : dysonRankSeries 1 q = durfeeSeries q := by
  simp [dysonRankSeries, durfeeSeries, pow_two]

end EulerianModularity
