/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 395: the sharpness construction

Take `z_k = 1` for the first `m = \lfloor n/2 \rfloor` indices and `z_k = i` for the remaining
`k = n - m`. If `\lvert\sum \epsilon_j z_j\rvert \le \sqrt 2`, then the real part (a signed sum of
`m` signs) and the imaginary part (a signed sum of `k` signs) both have absolute value at most `1`.
So the number of good sign patterns is at most `B_m B_k`, where `B_m` is the number of sign
vectors of length `m` with sum in `\{-1, 0, 1\}`. A central binomial estimate gives
`(m+1) B_m^2 \le 4 \cdot 4^m`, and therefore `n \cdot \#\{\text{good}\} \le 8 \cdot 2^n`.

The proof was written for `google-deepmind/formal-conjectures`; only the statement's name has been
changed to `Erdos395.Sharp.sharp_bound`.
-/

namespace Erdos395

namespace Sharp

private lemma succ_mul_centralBinom (a : ℕ) :
    (a + 1) * Nat.choose (2 * (a + 1)) (a + 1) = 2 * (2 * a + 1) * Nat.choose (2 * a) a := by
  have hfac1 : Nat.choose (2 * (a + 1)) (a + 1) * (a + 1).factorial * (a + 1).factorial =
      (2 * (a + 1)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a + 1 ≤ 2 * (a + 1) by omega)
    simpa [show 2 * (a + 1) - (a + 1) = a + 1 by omega] using h
  have hfac0 : Nat.choose (2 * a) a * a.factorial * a.factorial = (2 * a).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
    simpa [show 2 * a - a = a by omega] using h
  have hpos : 0 < (a + 1) * a.factorial * a.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hstep2 : (2 * (a + 1)).factorial = (2 * a + 2) * (2 * a + 1) * (2 * a).factorial := by
    rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hstep1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
  calc (a + 1) * Nat.choose (2 * (a + 1)) (a + 1) * ((a + 1) * a.factorial * a.factorial)
      = Nat.choose (2 * (a + 1)) (a + 1) * ((a + 1) * a.factorial) * ((a + 1) * a.factorial) := by ring
    _ = Nat.choose (2 * (a + 1)) (a + 1) * (a + 1).factorial * (a + 1).factorial := by rw [← hstep1]
    _ = (2 * (a + 1)).factorial := hfac1
    _ = (2 * a + 2) * (2 * a + 1) * (2 * a).factorial := hstep2
    _ = (2 * a + 2) * (2 * a + 1) * (Nat.choose (2 * a) a * a.factorial * a.factorial) := by rw [← hfac0]
    _ = 2 * (2 * a + 1) * Nat.choose (2 * a) a * ((a + 1) * a.factorial * a.factorial) := by ring

private lemma centralBinom_sq_bound (a : ℕ) :
    (2 * a + 1) * (Nat.choose (2 * a) a) ^ 2 ≤ 4 ^ (2 * a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := succ_mul_centralBinom a
    have hmul : (a + 1) ^ 2 * ((2 * (a + 1) + 1) * (Nat.choose (2 * (a + 1)) (a + 1)) ^ 2) ≤
        (a + 1) ^ 2 * 4 ^ (2 * (a + 1)) := by
      have hlhs : (a + 1) ^ 2 * ((2 * (a + 1) + 1) * (Nat.choose (2 * (a + 1)) (a + 1)) ^ 2) =
          4 * (2 * a + 3) * (2 * a + 1) * ((2 * a + 1) * (Nat.choose (2 * a) a) ^ 2) := by
        calc (a + 1) ^ 2 * ((2 * (a + 1) + 1) * (Nat.choose (2 * (a + 1)) (a + 1)) ^ 2)
            = (2 * a + 3) * ((a + 1) * Nat.choose (2 * (a + 1)) (a + 1)) ^ 2 := by ring
          _ = (2 * a + 3) * (2 * (2 * a + 1) * Nat.choose (2 * a) a) ^ 2 := by rw [hstep]
          _ = 4 * (2 * a + 3) * (2 * a + 1) * ((2 * a + 1) * (Nat.choose (2 * a) a) ^ 2) := by ring
      rw [hlhs]
      have h1 : 4 * (2 * a + 3) * (2 * a + 1) * ((2 * a + 1) * (Nat.choose (2 * a) a) ^ 2) ≤
          4 * (2 * a + 3) * (2 * a + 1) * 4 ^ (2 * a) :=
        Nat.mul_le_mul_left _ ih
      have h2 : 4 * (2 * a + 3) * (2 * a + 1) ≤ 16 * (a + 1) ^ 2 := by nlinarith
      have h3 : 4 * (2 * a + 3) * (2 * a + 1) * 4 ^ (2 * a) ≤
          16 * (a + 1) ^ 2 * 4 ^ (2 * a) :=
        Nat.mul_le_mul_right _ h2
      have hrhs : 16 * (a + 1) ^ 2 * 4 ^ (2 * a) = (a + 1) ^ 2 * 4 ^ (2 * (a + 1)) := by
        rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
        ring
      exact h1.trans (h3.trans_eq hrhs)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private def balancedSigns (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun b => |∑ i : Fin m, (if b i then (1 : ℤ) else -1)| ≤ 1

private lemma sum_bool_sign (m : ℕ) (b : Fin m → Bool) :
    (∑ i : Fin m, (if b i then (1 : ℤ) else -1)) =
      2 * ((Finset.univ.filter fun i : Fin m => b i = true).card : ℤ) - (m : ℤ) := by
  have hsplit : (∑ i : Fin m, (if b i then (1 : ℤ) else -1)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => b i = true), (1 : ℤ)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (b i = true)), (-1 : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => b i = true)
      (fun i => if b i then (1 : ℤ) else -1)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hfalse : b i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [hfalse]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin m => b i = true)).card +
      (Finset.univ.filter (fun i : Fin m => ¬ (b i = true))).card = m := by
    simpa using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i => b i = true) (fun _ => (1 : ℕ))
  omega

private lemma balancedSigns_card_le_choose (m : ℕ) :
    (balancedSigns m).card ≤
      if m % 2 = 0 then Nat.choose m (m / 2) else Nat.choose (m + 1) (m / 2 + 1) := by
  let f : (Fin m → Bool) → Finset (Fin m) := fun b => Finset.univ.filter (fun i => b i = true)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    funext i
    have hi : i ∈ f b₁ ↔ i ∈ f b₂ := by rw [h]
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : b₁ i <;> cases h2 : b₂ i
    · rfl
    · exfalso; rw [h1, h2] at hi; exact Bool.false_ne_true (hi.mpr rfl)
    · exfalso; rw [h1, h2] at hi; exact Bool.false_ne_true (hi.mp rfl)
    · rfl
  split_ifs with heven
  · have himg : (balancedSigns m).image f ⊆ (Finset.univ : Finset (Fin m)).powersetCard (m / 2) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hbal := (Finset.mem_filter.mp hb).2
      rw [sum_bool_sign] at hbal
      have habs := abs_le.mp hbal
      dsimp only [f]
      omega
    calc (balancedSigns m).card
        = ((balancedSigns m).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin m)).powersetCard (m / 2)).card := Finset.card_le_card himg
      _ = Nat.choose m (m / 2) := by simp
  · have himg : (balancedSigns m).image f ⊆
        (Finset.univ : Finset (Fin m)).powersetCard (m / 2) ∪
        (Finset.univ : Finset (Fin m)).powersetCard (m / 2 + 1) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hbal := (Finset.mem_filter.mp hb).2
      rw [sum_bool_sign] at hbal
      have habs := abs_le.mp hbal
      have hcases : (f b).card = m / 2 ∨ (f b).card = m / 2 + 1 := by
        dsimp only [f]
        omega
      rcases hcases with hc | hc
      · exact Or.inl ⟨Finset.subset_univ _, hc⟩
      · exact Or.inr ⟨Finset.subset_univ _, hc⟩
    calc (balancedSigns m).card
        = ((balancedSigns m).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin m)).powersetCard (m / 2) ∪
          (Finset.univ : Finset (Fin m)).powersetCard (m / 2 + 1)).card := Finset.card_le_card himg
      _ ≤ ((Finset.univ : Finset (Fin m)).powersetCard (m / 2)).card +
          ((Finset.univ : Finset (Fin m)).powersetCard (m / 2 + 1)).card := Finset.card_union_le _ _
      _ = Nat.choose m (m / 2) + Nat.choose m (m / 2 + 1) := by simp
      _ = Nat.choose (m + 1) (m / 2 + 1) := (Nat.choose_succ_succ m (m / 2)).symm

private lemma balancedSigns_sq_bound (m : ℕ) :
    (m + 1) * (balancedSigns m).card ^ 2 ≤ 4 * 4 ^ m := by
  have hle := balancedSigns_card_le_choose m
  by_cases heven : m % 2 = 0
  · simp only [heven, ↓reduceIte] at hle
    set a := m / 2
    have hm : m = 2 * a := by omega
    have hcb := centralBinom_sq_bound a
    have h1 : (m + 1) * (balancedSigns m).card ^ 2 ≤ (m + 1) * (Nat.choose m a) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
    rw [hm] at h1 ⊢
    calc (2 * a + 1) * (balancedSigns (2 * a)).card ^ 2
        ≤ (2 * a + 1) * (Nat.choose (2 * a) a) ^ 2 := h1
      _ ≤ 4 ^ (2 * a) := hcb
      _ ≤ 4 * 4 ^ (2 * a) := Nat.le_mul_of_pos_left _ (by positivity)
  · simp only [heven, ↓reduceIte] at hle
    set a := m / 2
    have hm : m = 2 * a + 1 := by omega
    have hcb := centralBinom_sq_bound (a + 1)
    have h1 : (m + 1) * (balancedSigns m).card ^ 2 ≤ (m + 1) * (Nat.choose (m + 1) (a + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
    have h3 : (m + 1) * (Nat.choose (m + 1) (a + 1)) ^ 2 ≤
        (2 * (a + 1) + 1) * (Nat.choose (2 * (a + 1)) (a + 1)) ^ 2 := by
      rw [show m + 1 = 2 * (a + 1) by omega]
      exact Nat.mul_le_mul_right _ (by omega)
    have h4 : 4 ^ (2 * (a + 1)) = 4 * 4 ^ m := by
      rw [show 2 * (a + 1) = m + 1 by omega, pow_succ']
    exact (h1.trans h3).trans (hcb.trans_eq h4)

/-- The construction `z_k = 1` (`k \le n/2`), `z_k = i` otherwise, gives probability at most
`8/n`. -/
theorem sharp_bound : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n := by
  refine ⟨8, fun n hn => ?_⟩
  set m := n / 2 with hm_def
  set k := n - m with hk_def
  have hmk : m + k = n := by omega
  let z : Fin n → ℂ := fun i => if (i : ℕ) < m then 1 else Complex.I
  refine ⟨z, ?_, ?_⟩
  · intro i
    dsimp only [z]
    split_ifs
    · rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
    · exact Complex.norm_I
  · set S : Set (Fin n → ℤ) :=
      {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ √2}
    let ψ : (Fin m → Bool) × (Fin k → Bool) → (Fin n → ℤ) := fun p i =>
      if h : (i : ℕ) < m then
        (if p.1 ⟨(i : ℕ), h⟩ then 1 else -1)
      else
        (if p.2 ⟨(i : ℕ) - m, by omega⟩ then 1 else -1)
    have hS_sub : S ⊆ (↑((balancedSigns m ×ˢ balancedSigns k).image ψ) : Set (Fin n → ℤ)) := by
      intro ε hε
      rcases hε with ⟨hsigns, hnorm⟩
      let b1 : Fin m → Bool := fun j => decide (ε ⟨j.val, by omega⟩ = 1)
      let b2 : Fin k → Bool := fun j => decide (ε ⟨m + j.val, by omega⟩ = 1)
      have hre : (∑ i : Fin n, (ε i : ℂ) * z i).re =
          ((∑ j : Fin m, (if b1 j then (1 : ℤ) else -1) : ℤ) : ℝ) := by
        have hre_sum : (∑ i : Fin n, (ε i : ℂ) * z i).re =
            ∑ i : Fin n, ((ε i : ℂ) * z i).re :=
          map_sum Complex.reAddGroupHom (fun i : Fin n => (ε i : ℂ) * z i) Finset.univ
        rw [hre_sum]
        have hsum_split : (∑ i : Fin n, ((ε i : ℂ) * z i).re) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), (ε i : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < m)]
          have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m),
              ((ε i : ℂ) * z i).re) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hnot : ¬ (i : ℕ) < m := (Finset.mem_filter.mp hi).2
            simp [z, hnot]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
          simp [z, hlt]
        rw [hsum_split, Int.cast_sum]
        refine Finset.sum_bij (fun i hi => ⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => ?_)
        dsimp only [b1]
        rcases hsigns i with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      have him : (∑ i : Fin n, (ε i : ℂ) * z i).im =
          ((∑ j : Fin k, (if b2 j then (1 : ℤ) else -1) : ℤ) : ℝ) := by
        have him_sum : (∑ i : Fin n, (ε i : ℂ) * z i).im =
            ∑ i : Fin n, ((ε i : ℂ) * z i).im :=
          map_sum Complex.imAddGroupHom (fun i : Fin n => (ε i : ℂ) * z i) Finset.univ
        rw [him_sum]
        have hsum_split : (∑ i : Fin n, ((ε i : ℂ) * z i).im) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m), (ε i : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < m)]
          have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m),
              ((ε i : ℂ) * z i).im) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hlt : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
            simp [z, hlt]
          rw [hzero, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnot : ¬ (i : ℕ) < m := (Finset.mem_filter.mp hi).2
          simp [z, hnot]
        rw [hsum_split, Int.cast_sum]
        refine Finset.sum_bij (fun i hi => ⟨(i : ℕ) - m, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ h₁ a₂ h₂ h => by
            have ha₁ := (Finset.mem_filter.mp h₁).2
            have ha₂ := (Finset.mem_filter.mp h₂).2
            have hval : (a₁ : ℕ) - m = (a₂ : ℕ) - m := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨m + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => ?_)
        have hge : ¬ (i : ℕ) < m := (Finset.mem_filter.mp hi).2
        have heq : (⟨m + ((i : ℕ) - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        dsimp only [b2]
        simp only [heq]
        rcases hsigns i with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      set S1 : ℤ := ∑ j : Fin m, (if b1 j then (1 : ℤ) else -1)
      set S2 : ℤ := ∑ j : Fin k, (if b2 j then (1 : ℤ) else -1)
      have hsq : (S1 : ℝ) ^ 2 + (S2 : ℝ) ^ 2 ≤ 2 := by
        have hnsq : ‖∑ i : Fin n, (ε i : ℂ) * z i‖ ^ 2 ≤ (√2) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin n, (ε i : ℂ) * z i), Real.sqrt_nonneg 2]) hnorm
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, hre, him] at hnsq
        linarith
      have hsqZ : S1 ^ 2 + S2 ^ 2 ≤ 2 := by exact_mod_cast hsq
      have hS1 : |S1| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      have hS2 : |S2| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(b1, b2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2⟩⟩, ?_⟩
      funext i
      dsimp only [ψ, b1, b2]
      by_cases hi : (i : ℕ) < m
      · simp only [hi, ↓reduceDIte]
        have heq : (⟨(i : ℕ), by omega⟩ : Fin n) = i := Fin.ext rfl
        simp only [heq]
        rcases hsigns i with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      · simp only [hi, ↓reduceDIte]
        have heq : (⟨m + ((i : ℕ) - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp only [heq]
        rcases hsigns i with hneg | hpos
        · simp [hneg]
        · simp [hpos]
    have hcard_le : signedSumCount z √2 ≤ (balancedSigns m).card * (balancedSigns k).card := by
      change S.ncard ≤ (balancedSigns m).card * (balancedSigns k).card
      calc S.ncard
          ≤ (↑((balancedSigns m ×ˢ balancedSigns k).image ψ) : Set (Fin n → ℤ)).ncard :=
            Set.ncard_le_ncard hS_sub (Finset.finite_toSet _)
        _ = ((balancedSigns m ×ˢ balancedSigns k).image ψ).card := Set.ncard_coe_finset _
        _ ≤ (balancedSigns m ×ˢ balancedSigns k).card := Finset.card_image_le
        _ = (balancedSigns m).card * (balancedSigns k).card := Finset.card_product _ _
    have hnat : n * signedSumCount z √2 ≤ 8 * 2 ^ n := by
      have hsq_nat : (n * signedSumCount z √2) ^ 2 ≤ (8 * 2 ^ n) ^ 2 := by
        have hm2 : n ≤ 2 * m + 1 := by omega
        have hk2 : n ≤ 2 * k := by omega
        have hmk_sq : n ^ 2 ≤ 4 * (m + 1) * (k + 1) := by nlinarith
        have hm_b := balancedSigns_sq_bound m
        have hk_b := balancedSigns_sq_bound k
        have h1 : (n * signedSumCount z √2) ^ 2 ≤
            4 * (m + 1) * (k + 1) * (signedSumCount z √2) ^ 2 := by
          calc (n * signedSumCount z √2) ^ 2
              = n ^ 2 * (signedSumCount z √2) ^ 2 := by ring
            _ ≤ (4 * (m + 1) * (k + 1)) * (signedSumCount z √2) ^ 2 :=
                Nat.mul_le_mul_right _ hmk_sq
        have h2 : 4 * (m + 1) * (k + 1) * (signedSumCount z √2) ^ 2 ≤
            4 * ((m + 1) * (balancedSigns m).card ^ 2) * ((k + 1) * (balancedSigns k).card ^ 2) := by
          have hsqc : (signedSumCount z √2) ^ 2 ≤
              (balancedSigns m).card ^ 2 * (balancedSigns k).card ^ 2 := by
            calc (signedSumCount z √2) ^ 2
                ≤ ((balancedSigns m).card * (balancedSigns k).card) ^ 2 :=
                  Nat.pow_le_pow_left hcard_le 2
              _ = (balancedSigns m).card ^ 2 * (balancedSigns k).card ^ 2 := by ring
          calc 4 * (m + 1) * (k + 1) * (signedSumCount z √2) ^ 2
              ≤ 4 * (m + 1) * (k + 1) * ((balancedSigns m).card ^ 2 * (balancedSigns k).card ^ 2) :=
                Nat.mul_le_mul_left _ hsqc
            _ = 4 * ((m + 1) * (balancedSigns m).card ^ 2) * ((k + 1) * (balancedSigns k).card ^ 2) := by ring
        have h3 : 4 * ((m + 1) * (balancedSigns m).card ^ 2) * ((k + 1) * (balancedSigns k).card ^ 2) ≤
            4 * (4 * 4 ^ m) * (4 * 4 ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_b) hk_b
        have h4 : 4 * (4 * 4 ^ m) * (4 * 4 ^ k) = (8 * 2 ^ n) ^ 2 := by
          have hpow : 4 ^ m * 4 ^ k = (2 ^ n) ^ 2 := by
            rw [← pow_add, hmk, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
          calc 4 * (4 * 4 ^ m) * (4 * 4 ^ k) = 64 * (4 ^ m * 4 ^ k) := by ring
            _ = 64 * (2 ^ n) ^ 2 := by rw [hpow]
            _ = (8 * 2 ^ n) ^ 2 := by ring
        exact (h1.trans h2).trans (h3.trans_eq h4)
      by_contra hlt
      have hlt' : 8 * 2 ^ n < n * signedSumCount z √2 := Nat.lt_of_not_ge hlt
      have hsq_lt : (8 * 2 ^ n) ^ 2 < (n * signedSumCount z √2) ^ 2 := by
        rw [sq, sq]
        exact Nat.mul_lt_mul_of_lt_of_lt hlt' hlt'
      omega
    have hreal : (n : ℝ) * (signedSumCount z √2 : ℝ) ≤ 8 * (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
      (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
    linarith

end Sharp

end Erdos395
