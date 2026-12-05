# Erdős Problem 395: Reverse Littlewood–Offord at Radius √2 and Sharpness, in Lean 4

[Erdős Problem 395](https://www.erdosproblems.com/395) asks whether there exists an absolute
constant `c > 0` such that for every `n ≥ 1`, every tuple of unit complex numbers `z₁, …, zₙ ∈ ℂ`,
and uniformly random signs `εᵢ ∈ {-1, 1}`,

```text
Pr[ ‖ε₁ z₁ + ⋯ + εₙ zₙ‖ ≤ √2 ] ≥ c / n .
```

He, Juškevičius, Narayanan, and Spiro (2024, `arXiv:2408.11034`, Theorem 1.1) resolved this problem
in the affirmative. Alongside the main lower bound, this repository proves both sharpness theorems
recorded in `FormalConjectures/ErdosProblems/395.lean` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/ErdosProblems/395.lean):

1. `Erdos395.erdos_395`: the `c / n` lower bound at radius `√2` (He–Juškevičius–Narayanan–Spiro 2024).
2. `Erdos395.erdos_395.variants.one`: Carnielli and Carolino's (2011) observation that Erdős's
   original radius-`1` threshold fails for even `n`.
3. `Erdos395.erdos_395.variants.sharp`: the `8 / n` upper bound showing that order `1 / n` at
   radius `√2` is best possible.

The definition `signedSumCount` and all three theorem statements in `Challenge.lean` and
`Solution.lean` match `FormalConjectures/ErdosProblems/395.lean` verbatim.

## Layout

- `Challenge.lean`: `signedSumCount` and all three statements with `sorry` (the audit surface).
- `Solution.lean`: all three statements proved with standard Lean axioms only.
- `Erdos395/Defs.lean`: `signedSumCount`, sharing exact imports with `Challenge.lean`.
- `Erdos395/ZeroTrigCore.lean`: trigonometry-free semicircle geometry, `variants.one`, greedy
  `(3/5)`-far pair dichotomy, and 3-step absorption into the `√2` disk.
- `Erdos395/PairingEngine.lean`: orthogonal sum-and-difference basis `(u + v, u - v)` and
  quadrant grid packing on `ℤ × ℤ`.
- `Erdos395/PairingProb.lean`: Boolean sign-cube symmetries, step absorption, 2-copy second-moment
  collision bound (HJNS24 Lemma 2.3), paired lower bounds at radii `1` and `√2` (HJNS24 Prop. 2.1),
  and permutation bridges.
- `Erdos395/EvenCase.lean`: single-cluster virtual-rotation bound (HJNS24 Lemma 3.6), two-cluster
  stability bound, and complete proof for all even `n = 2m` (HJNS24 Theorem 3.8).
- `Erdos395/MainGlue.lean`: odd-`n` reduction via greedy `(3/5)`-far 3-step absorption vs. short-arc
  1-step peeling, completing `Erdos395.erdos_395` for all `n ≥ 1`.
- `Erdos395/Sharp.lean`: central binomial estimate proving `Erdos395.erdos_395.variants.sharp` with `C = 8`.
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and metadata.

## Trigonometry-Free Adaptation

Whereas Sections 2–3 of He–Juškevičius–Narayanan–Spiro (2024) parameterize unit vectors via polar
angles (`arg`, `sin`, `cos`, `arcsin(0.1)`, `7π/24`), our Lean proof replaces every angle argument
with polynomial complex algebra: dot/determinant identities (`cDot`, `cDet`), obtuse chord
monotonicity along the upper semicircle (`semicircle_obtuse_normSq_le`), orthogonal sum-difference
decomposition (`orthogonal_sum_diff_decomp`), and the exact rational inner-product threshold `3/5`.

## Checking

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Verified with Lean `v4.37.0-rc1` and `lake comparator` across all three bundled kernels
(`Lean default kernel`, `NanoDa`, and `con-ron`). All three theorems depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and Disclosure

The Lean formalization was produced by AI coding agents (Claude and Gemini) and verified
mechanically by Lean, NanoDa, and con-ron; no human edited the Lean source or performed
line-by-line manual mathematical review. Full provenance and related formalizations
(`google-deepmind/formal-conjectures` and `plby/lean-proofs`) are documented in
`formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- X. He, T. Juškevičius, B. Narayanan, S. Spiro, *The Reverse Littlewood–Offord problem of
  Erdős*, arXiv:2408.11034 (2024).
- W. Carnielli, P. K. Carolino, *Adjusting a conjecture of Erdős*, Contrib. Discrete Math. 6
  (2011), 154–159.
- P. Erdős, *On a lemma of Littlewood and Offord*, Bull. Amer. Math. Soc. 51 (1945), 898–902.
