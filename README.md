# On the Modularity of Eulerian Series

**Assembled by AxiomProver.**

Lean formalization of Ken Ono's *On the Modularity of Eulerian Series* [Ono]. It proves both main
theorems as the manuscript does, from the summands of the series rather than their product
formulas:

* **Theorem 1.1**, [`EulerianModularity.durfeeE_modular`](EulerianModularity/Durfee/Modularity.lean):
  for `E(τ) = q^{-1/24} P(q)`, where `P` is the Durfee square series, `E(τ + 1) = e^{-πi/12} E(τ)`
  and `E(-1/τ) = E(τ) / √(-iτ)` on the upper half-plane. The proof passes through the symmetric
  determinant of the twisted discrete Laplacian on a finite rectangular lattice, averaged over its
  boundary parameters. Dedekind's laws (1.5) and the inversion formula (1.7) follow
  ([`EulerianModularity/Durfee/Eta.lean`](EulerianModularity/Durfee/Eta.lean)).
* **Theorem 1.2**,
  [`EulerianModularity.rogersRamanujan_modular`](EulerianModularity/RogersRamanujan/Modularity.lean):
  `(q^{-1/60} G(q), q^{11/60} H(q))` is a weakly holomorphic vector-valued modular function of
  weight zero for `SL₂(ℤ)`, with `ρ(T) = diag(ζ₆₀⁻¹, ζ₆₀¹¹)` and
  `ρ(S) = (2/√5) [[sin 2π/5, sin π/5], [sin π/5, -sin 2π/5]]`.

All lemmas, the proposition, the remarks and the combinatorics of Section 2 are formalized as well.
The results are unconditional.

Build with `lake exe cache get && lake build` using the pinned Lean and mathlib versions. See
[references.bib](references.bib).

## Manuscript departures

* Lemma 3.3 evaluates the Gaussian integral with mathlib's `integral_gaussian` rather than in polar
  coordinates ([`EulerianModularity/Durfee/MeanSquare.lean`](EulerianModularity/Durfee/MeanSquare.lean)).
* Step 3 of Proposition 5.2 bounds the paired end rows by a telescoping estimate rather than the
  product inequality ([`EulerianModularity/Lattice/Limit.lean`](EulerianModularity/Lattice/Limit.lean)).
* The limits `X_L → G, H` of Section 6.1 go through a finite `q`-binomial expansion
  ([`EulerianModularity/RogersRamanujan/GapPartitions.lean`](EulerianModularity/RogersRamanujan/GapPartitions.lean)).
* The product identities (1.2) and (1.3) are derived for `0 < q < 1` as in the second remark of
  Section 6.2 and extended to `|q| < 1` by the identity theorem
  ([`EulerianModularity/RogersRamanujan/ComplexProducts.lean`](EulerianModularity/RogersRamanujan/ComplexProducts.lean)).
* The recurrence (6.1) is stated for `ε ≤ 1`, the manuscript's standing assumption `ε ∈ {0, 1}`
  ([`EulerianModularity.gapPolynomial_rec`](EulerianModularity/RogersRamanujan/GapPartitions.lean)).
* The weight `±1/2` modularity of `η` and `E` in Section 1 is formalized as the two transformation
  laws for the generators `T` and `S`.
