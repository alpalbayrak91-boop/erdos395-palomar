/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395

@[expose] public section

/-!
# Erdős Problem 395: Reverse Littlewood–Offord at Radius `√2` and Sharpness, Proved

All three statements match `Challenge.lean` and `FormalConjectures/ErdosProblems/395.lean`
in `google-deepmind/formal-conjectures` verbatim:

1. `Erdos395.erdos_395` is proved in `Erdos395.MainGlue.main_bound_proof`.
2. `Erdos395.erdos_395.variants.one` is proved in `Erdos395.ZeroTrigCore.variants_one_proof`.
3. `Erdos395.erdos_395.variants.sharp` is proved in `Erdos395.Sharp.sharp_bound`.
-/

namespace Erdos395

/-- He, Juškevičius, Narayanan, and Spiro (2024) resolved Erdős Problem 395 in the affirmative:
the probability that `‖∑ εᵢ zᵢ‖ ≤ √2` is `≫ 1/n`. -/
theorem erdos_395 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z √2 : ℝ) / 2 ^ n :=
  main_bound_proof

/-- Carnielli and Carolino (2011) observed that Erdős's original radius-`1` formulation fails. -/
theorem erdos_395.variants.one : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n :=
  variants_one_proof

/-- The bound `1/n` in `erdos_395` is best possible up to a constant factor. -/
theorem erdos_395.variants.sharp : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n :=
  Sharp.sharp_bound

end Erdos395
