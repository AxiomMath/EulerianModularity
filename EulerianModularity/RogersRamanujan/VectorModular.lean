/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Weakly holomorphic vector-valued modular functions

Following Section 1 of the manuscript: a vector `F` of holomorphic functions on the upper
half-plane with `F(γτ) = ρ(γ) F(τ)` for all `γ ∈ SL₂(ℤ)`, for a group homomorphism
`ρ : SL₂(ℤ) → GL_d(ℂ)`, whose components have expansions in powers of `q^{1/n}`
(`q = e^{2πiτ}`) with only finitely many negative exponents, is a weakly holomorphic
vector-valued modular function of weight zero for `SL₂(ℤ)`.
-/

public noncomputable section

namespace EulerianModularity

open scoped Real

open Complex Matrix
open scoped UpperHalfPlane
open scoped MatrixGroups Manifold

/-- `F : ℍ → ℂ^d` is a weakly holomorphic vector-valued modular function of weight zero for
`SL₂(ℤ)` with respect to `ρ`, with expansions in powers of `q^{1/n}`. -/
structure IsWeaklyHolomorphicVectorModular {d : ℕ} (n : ℕ) (ρ : SL(2, ℤ) →* GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) : Prop where
  /-- Each component is holomorphic on `ℍ`. -/
  holomorphic : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => F τ i
  /-- The transformation law `F(γτ) = ρ(γ) F(τ)` of weight zero. -/
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) = (ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ
  /-- Each component is `∑_{m ≥ m₀} c_m q^{m/n}`, with finitely many negative exponents. -/
  expansion : ∀ i, ∃ (m₀ : ℤ) (c : ℤ → ℂ), (∀ m < m₀, c m = 0) ∧
    ∀ τ : ℍ, HasSum (fun m : ℤ => c m * cexp (2 * π * I * m * τ / n)) (F τ i)

end EulerianModularity
