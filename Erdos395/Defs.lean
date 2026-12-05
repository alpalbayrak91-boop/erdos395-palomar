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
# Erdős Problem 395: definitions

The definition is that of `FormalConjectures/ErdosProblems/395.lean` in
`google-deepmind/formal-conjectures`, copied verbatim. The imports are those of `Challenge.lean`,
so that the elaborated term is the same.
-/

namespace Erdos395

/-- The number of sign patterns `\epsilon \in \{-1,1\}^n` with
`\lvert \epsilon_1z_1+\cdots+\epsilon_nz_n\rvert \leq r`. -/
noncomputable def signedSumCount {n : ℕ} (z : Fin n → ℂ) (r : ℝ) : ℕ :=
  {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ r}.ncard

end Erdos395
