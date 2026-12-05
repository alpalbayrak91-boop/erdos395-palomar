/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 395: Reverse Littlewood–Offord at Radius `√2` and Sharpness

For unit complex numbers `z₁, ..., zₙ ∈ ℂ` and independent uniform signs `εᵢ ∈ {-1, 1}`,
Erdős Problem 395 (https://www.erdosproblems.com/395) asks whether the probability that
`‖ε₁ z₁ + ⋯ + εₙ zₙ‖ ≤ √2` is `≫ 1/n`.

This Challenge records all three solved declarations of
`FormalConjectures/ErdosProblems/395.lean` in `google-deepmind/formal-conjectures`:

1. `Erdos395.erdos_395`: He, Juškevičius, Narayanan, and Spiro (2024, arXiv:2408.11034) proved
   that there exists an absolute constant `c > 0` such that for all `n ≥ 1` and unit complex
   numbers `z₁, ..., zₙ`, at least `(c / n) 2^n` sign patterns have signed sum of norm at
   most `√2`.
2. `Erdos395.erdos_395.variants.one`: Carnielli and Carolino (2011) observed that radius `√2`
   cannot be reduced to `1` (taking `z₁ = 1` and `z₂ = i` at `n = 2` gives norm `√2 > 1` for
   all four sign patterns).
3. `Erdos395.erdos_395.variants.sharp`: The order `1/n` in `erdos_395` is best possible: taking
   `z_k = 1` for half the indices and `z_k = i` for the rest gives probability `O(1/n)`.

The definition `signedSumCount` and all three theorem statements match
`FormalConjectures/ErdosProblems/395.lean` verbatim and depend only on Mathlib.
-/

namespace Erdos395

/-- The number of sign patterns `ε ∈ {-1, 1}^n` with `‖ε₁ z₁ + ⋯ + εₙ zₙ‖ ≤ r`. -/
noncomputable def signedSumCount {n : ℕ} (z : Fin n → ℂ) (r : ℝ) : ℕ :=
  {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ r}.ncard

/-- He, Juškevičius, Narayanan, and Spiro (2024) resolved Erdős Problem 395 in the affirmative:
the probability that `‖∑ εᵢ zᵢ‖ ≤ √2` is `≫ 1/n`. -/
theorem erdos_395 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z √2 : ℝ) / 2 ^ n := by
  sorry

/-- Carnielli and Carolino (2011) observed that Erdős's original radius-`1` formulation fails. -/
theorem erdos_395.variants.one : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n := by
  sorry

/-- The bound `1/n` in `erdos_395` is best possible up to a constant factor. -/
theorem erdos_395.variants.sharp : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n := by
  sorry

end Erdos395
