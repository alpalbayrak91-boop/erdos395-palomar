/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395.Defs
public import Erdos395.ZeroTrigCore
public import Erdos395.PairingEngine
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Erdős Problem 395: Pairing Probability & Collision Bounds (HJNS24 Section 2)

This module establishes the Boolean hypercube invariance combinators, the two-copy 2D grid
collision lower bound (`two_copy_collision_bound`, HJNS24 Lemma 2.3), the division-free paired
concentration bound (`prop_2_1_paired_mul`, HJNS24 Proposition 2.1), and the `ℕ`-indexed
semicircle chain and even/odd pairing bijections.
-/

namespace Erdos395

open scoped BigOperators
open Classical

/-! ### 1. Basic Norm/Sign Equivalences and `boolGood` Combinators -/

lemma pSign_eq_bSign (b : Bool) : pSign b = bSign b := rfl

lemma bSign_nxor_mul (x y : Bool) : bSign (!(Bool.xor x y)) = bSign x * bSign y := by
  cases x <;> cases y <;> simp [bSign]

lemma normSq_eq_one_of_norm {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, hz, one_pow]

lemma norm_le_iff_normSq_le {w : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖w‖ ≤ r ↔ Complex.normSq w ≤ r ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact ⟨fun h => pow_le_pow_left₀ (norm_nonneg w) h 2,
    fun h => le_of_pow_le_pow_left₀ two_ne_zero hr h⟩

lemma norm_le_one_iff_normSq {w : ℂ} : ‖w‖ ≤ 1 ↔ Complex.normSq w ≤ 1 := by
  simpa using norm_le_iff_normSq_le (r := 1) zero_le_one

lemma norm_le_sqrt_two_iff_normSq {w : ℂ} : ‖w‖ ≤ √2 ↔ Complex.normSq w ≤ 2 := by
  rw [norm_le_iff_normSq_le (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]

noncomputable def boolGood {n : ℕ} (z : Fin n → ℂ) (r : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => ‖∑ i, bSign (b i) * z i‖ ≤ r

lemma boolGood_card_eq {n : ℕ} (z : Fin n → ℂ) (r : ℝ) :
    (boolGood z r).card = signedSumCount z r :=
  card_boolCube_eq_signedSumCount z r

lemma boolGood_mono {n : ℕ} (z : Fin n → ℂ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (boolGood z r₁).card ≤ (boolGood z r₂).card := by
  apply Finset.card_le_card
  intro b hb
  simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact hb.trans hr

/-- Permutation and sign-flip invariance of `(boolGood z r).card`. -/
lemma boolGood_card_perm_sign {m n : ℕ} (σ : Fin m ≃ Fin n) (s : Fin m → Bool)
    (z : Fin n → ℂ) (r : ℝ) :
    (boolGood (fun i => bSign (s i) * z (σ i)) r).card = (boolGood z r).card := by
  let Φ : (Fin m → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b j => !(Bool.xor (s (σ.symm j)) (b (σ.symm j)))
      invFun := fun b' i => !(Bool.xor (s i) (b' (σ i)))
      left_inv := fun b => by
        ext i; simp only [Equiv.symm_apply_apply]
        cases s i <;> cases b i <;> rfl
      right_inv := fun b' => by
        ext j; simp only [Equiv.apply_symm_apply]
        cases s (σ.symm j) <;> cases b' j <;> rfl }
  apply Finset.card_bij (fun b _ => Φ b)
  · intro b hb
    simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hsum : (∑ j : Fin n, bSign (Φ b j) * z j) =
        ∑ i : Fin m, bSign (b i) * (bSign (s i) * z (σ i)) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Φ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, bSign_nxor_mul]
      ring
    rwa [hsum]
  · intro b₁ _ b₂ _ h; exact Φ.injective h
  · intro b' hb'
    refine ⟨Φ.symm b', ?_, Φ.apply_symm_apply b'⟩
    simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
    have hsum : (∑ i : Fin m, bSign (Φ.symm b' i) * (bSign (s i) * z (σ i))) =
        ∑ j : Fin n, bSign (b' j) * z j := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb_eq : bSign (Φ.symm b' i) * bSign (s i) = bSign (b' (σ i)) := by
        simp only [Φ, Equiv.coe_fn_symm_mk]
        cases s i <;> cases b' (σ i) <;> simp [bSign]
      calc bSign (Φ.symm b' i) * (bSign (s i) * z (σ i))
          = (bSign (Φ.symm b' i) * bSign (s i)) * z (σ i) := by ring
        _ = bSign (b' (σ i)) * z (σ i) := by rw [hb_eq]
    rwa [hsum]

/-- Unit-modulus complex rotation invariance of `(boolGood z r).card`. -/
lemma boolGood_card_mul_unit {n : ℕ} {ω : ℂ} (hω : Complex.normSq ω = 1)
    (z : Fin n → ℂ) (r : ℝ) :
    (boolGood (fun i => ω * z i) r).card = (boolGood z r).card := by
  have hnorm_ω : ‖ω‖ = 1 := by
    rw [Complex.norm_def, hω, Real.sqrt_one]
  congr 1; ext b
  simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum : (∑ i, bSign (b i) * (ω * z i)) = ω * ∑ i, bSign (b i) * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, norm_mul, hnorm_ω, one_mul]

/-- Unified `k`-step sign absorption across any index partition `Fin m ⊕ Fin k ≃ Fin n`. -/
lemma boolGood_card_step_absorb {m k n : ℕ} (σ : Sum (Fin m) (Fin k) ≃ Fin n)
    (z : Fin n → ℂ) {r₁ r₂ : ℝ}
    (habs : ∀ w : ℂ, ‖w‖ ≤ r₁ →
      ∃ e : Fin k → Bool, ‖w + ∑ j : Fin k, bSign (e j) * z (σ (Sum.inr j))‖ ≤ r₂) :
    (boolGood (fun i => z (σ (Sum.inl i))) r₁).card ≤ (boolGood z r₂).card := by
  let z₁ : Fin m → ℂ := fun i => z (σ (Sum.inl i))
  let z₂ : Fin k → ℂ := fun j => z (σ (Sum.inr j))
  let pickE : (Fin m → Bool) → (Fin k → Bool) :=
    fun b => if h : ‖∑ i, bSign (b i) * z₁ i‖ ≤ r₁ then Classical.choose (habs _ h) else fun _ => true
  let ψ : (Fin m → Bool) → (Fin n → Bool) :=
    fun b x => match σ.symm x with
      | Sum.inl i => b i
      | Sum.inr j => pickE b j
  refine Finset.card_le_card_of_injOn ψ ?_ ?_
  · intro b hb
    have hb' : b ∈ boolGood z₁ r₁ := hb
    simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    have hpe : pickE b = Classical.choose (habs _ hb') := dif_pos hb'
    have hspec := Classical.choose_spec (habs _ hb')
    have hsum : (∑ x : Fin n, bSign (ψ b x) * z x) =
        (∑ i : Fin m, bSign (b i) * z₁ i) + ∑ j : Fin k, bSign (pickE b j) * z₂ j := by
      rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun idx _ => ?_ <;> simp [ψ, z₁, z₂]
    change ψ b ∈ boolGood z r₂
    rw [boolGood, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hsum, hpe]
    exact hspec
  · intro b₁ _ b₂ _ heq
    ext i
    have hi := congr_fun heq (σ (Sum.inl i))
    simpa [ψ] using hi

/-- Canonical equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)`. -/
def pairSumEquiv (m : ℕ) : Sum (Fin m) (Fin m) ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)

/-- Pairing vector layout on `Fin (2 * m)` with first half `u` and second half `v`. -/
def pairVec {m : ℕ} (u v : Fin m → ℂ) : Fin (2 * m) → ℂ :=
  fun x => match (pairSumEquiv m).symm x with
    | Sum.inl k => u k
    | Sum.inr k => v k

lemma boolGood_pairVec_card_eq {m : ℕ} (u v : Fin m → ℂ) (r : ℝ) :
    (Finset.univ.filter (fun e : Fin m → (Bool × Bool) =>
      ‖∑ k : Fin m, (pSign (e k).1 * u k + pSign (e k).2 * v k)‖ ≤ r)).card =
    (boolGood (pairVec u v) r).card := by
  let eqv := pairSumEquiv m
  let Ξ : (Fin m → (Bool × Bool)) ≃ (Fin (2 * m) → Bool) :=
    { toFun := fun e x => match eqv.symm x with
        | Sum.inl k => (e k).1
        | Sum.inr k => (e k).2
      invFun := fun b k => (b (eqv (Sum.inl k)), b (eqv (Sum.inr k)))
      left_inv := fun e => by ext k <;> simp [eqv]
      right_inv := fun b => by
        ext x
        rcases h : eqv.symm x with k | k
        · have hx : eqv (Sum.inl k) = x := (eqv.eq_symm_apply).mp h.symm
          simp [h, hx]
        · have hx : eqv (Sum.inr k) = x := (eqv.eq_symm_apply).mp h.symm
          simp [h, hx] }
  apply Finset.card_bij (fun e _ => Ξ e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolGood] at he ⊢
    have hsum : (∑ x : Fin (2 * m), bSign (Ξ e x) * pairVec u v x) =
        ∑ k : Fin m, (pSign (e k).1 * u k + pSign (e k).2 * v k) := by
      rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (pairSumEquiv m).symm (eqv (Sum.inl k)) = Sum.inl k := eqv.symm_apply_apply _
      have h2 : (pairSumEquiv m).symm (eqv (Sum.inr k)) = Sum.inr k := eqv.symm_apply_apply _
      dsimp only [Ξ, pairVec]
      change bSign (match (pairSumEquiv m).symm (eqv (Sum.inl k)) with | Sum.inl k => (e k).1 | Sum.inr k => (e k).2) *
          (match (pairSumEquiv m).symm (eqv (Sum.inl k)) with | Sum.inl k => u k | Sum.inr k => v k) +
        bSign (match (pairSumEquiv m).symm (eqv (Sum.inr k)) with | Sum.inl k => (e k).1 | Sum.inr k => (e k).2) *
          (match (pairSumEquiv m).symm (eqv (Sum.inr k)) with | Sum.inl k => u k | Sum.inr k => v k) = _
      rw [h1, h2, pSign_eq_bSign, pSign_eq_bSign]
    rwa [hsum]
  · intro e₁ _ e₂ _ h; exact Ξ.injective h
  · intro b hb
    refine ⟨Ξ.symm b, ?_, Ξ.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolGood] at hb ⊢
    have hsum : (∑ k : Fin m, (pSign ((Ξ.symm b k).1) * u k + pSign ((Ξ.symm b k).2) * v k)) =
        ∑ x : Fin (2 * m), bSign (b x) * pairVec u v x := by
      rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (pairSumEquiv m).symm (eqv (Sum.inl k)) = Sum.inl k := eqv.symm_apply_apply _
        dsimp only [Ξ, pairVec]; rw [h1, pSign_eq_bSign]; rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h2 : (pairSumEquiv m).symm (eqv (Sum.inr k)) = Sum.inr k := eqv.symm_apply_apply _
        dsimp only [Ξ, pairVec]; rw [h2, pSign_eq_bSign]; rfl
    rwa [hsum]

/-! ### 2. Two-Copy Collision Lemma (HJNS24 Lemma 2.3) & Paired Proposition 2.1 -/

noncomputable def clampIdx (N : ℕ) (hN : 0 < N) (r : ℝ) : Fin N :=
  ⟨min ⌊r⌋₊ (N - 1), by omega⟩

lemma clampIdx_val_of_bounds {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hrN : r < N) :
    (clampIdx N hN r).val = ⌊r⌋₊ := by
  have hlt : ⌊r⌋₊ < N := (Nat.floor_lt hr0).mpr hrN
  simp only [clampIdx]
  omega

/-- Polymorphic fiber Cauchy–Schwarz: `|G|^2 ≤ |β| * |{(a, b) ∈ G × G : f a = f b}|`. -/
lemma card_sq_le_card_mul_diag {α β : Type*} [Fintype β] [DecidableEq β] (G : Finset α) (f : α → β) :
    G.card ^ 2 ≤ Fintype.card β * ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
  let fib : β → Finset α := fun c => G.filter (fun b => f b = c)
  have hfib_sum : (∑ c : β, (fib c).card) = G.card := by
    simp only [fib, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hfib_sq : (∑ c : β, (fib c).card ^ 2) = ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
    have hsq_prod : ∀ c : β, (fib c).card ^ 2 = ((fib c) ×ˢ (fib c)).card := fun c => by
      rw [Finset.card_product, sq]
    simp_rw [hsq_prod]
    have hprod_eq : ∀ c : β, (fib c) ×ˢ (fib c) =
        (G ×ˢ G).filter (fun p => f p.1 = c ∧ f p.2 = c) := by
      intro c; ext ⟨b₁, b₂⟩
      simp only [fib, Finset.mem_product, Finset.mem_filter]
      tauto
    simp_rw [hprod_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heq : f p.1 = f p.2
    · rw [ite_cond_eq_true _ _ (eq_true heq)]
      have h1 : (∑ x : β, if f p.1 = x ∧ f p.2 = x then 1 else 0) =
          ∑ x : β, if f p.2 = x then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [heq]; by_cases hx : f p.2 = x <;> simp [hx]
      rw [h1, Finset.sum_ite_eq]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false heq)]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) heq
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β)) (f := fun c => (fib c).card)
  simpa [hfib_sum, hfib_sq] using hcs

/-- **HJNS24 Lemma 2.3 (Two-Copy Grid Collision Lower Bound):** -/
theorem two_copy_collision_bound {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (w : Fin m → ℂ)
    (hw : ∀ k, Complex.normSq (w k) ≤ 1) :
    (2 : ℝ) ^ (2 * m) ≤ (16 * (K : ℝ) ^ 2 * (m : ℝ)) *
      ((Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
        ‖(∑ k, pSign (p.1 k) * w k) - (∑ k, pSign (p.2 k) * w k)‖ ≤ (6 : ℝ) / K)).card : ℝ) := by
  let S : (Fin m → Bool) → ℂ := fun b => ∑ k, bSign (b k) * w k
  let G : Finset (Fin m → Bool) := Finset.univ.filter (fun b => Complex.normSq (S b) ≤ 2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_w : (∑ k, Complex.normSq (w k)) ≤ 2 * (m : ℝ) - (m : ℝ) := by
    calc (∑ k, Complex.normSq (w k)) ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ => hw k
      _ = (m : ℝ) := by simp
      _ = 2 * (m : ℝ) - (m : ℝ) := by ring
  have hG_markov := markov_bSign_normSq_le w (B := 2 * (m : ℝ)) (c := (m : ℝ)) (by linarith) hsum_w
  have hG_half : (2 : ℝ) ^ m ≤ 2 * (G.card : ℝ) := by
    have hdiv : (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hm_ne]
    rw [hdiv] at hG_markov
    linarith
  let s : ℕ := m.sqrt + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hN_pos : 0 < K * s := Nat.mul_pos hK hs_pos
  have hm_lt_s2 : m < s * s := Nat.lt_succ_sqrt m
  have hs2_le_4m : s * s ≤ 4 * m := by
    have hsq1 : 1 ≤ m.sqrt := Nat.sqrt_pos.mpr hm
    have hs_le : s ≤ 2 * m.sqrt := by dsimp [s]; omega
    calc s * s ≤ (2 * m.sqrt) * (2 * m.sqrt) := Nat.mul_le_mul hs_le hs_le
      _ = 4 * (m.sqrt * m.sqrt) := by ring
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.sqrt_le m)
  let rx : (Fin m → Bool) → ℝ := fun b => ((S b).re + 2 * (s : ℝ)) * (K : ℝ) / 4
  let ry : (Fin m → Bool) → ℝ := fun b => ((S b).im + 2 * (s : ℝ)) * (K : ℝ) / 4
  let cell : (Fin m → Bool) → Fin (K * s) × Fin (K * s) :=
    fun b => (clampIdx (K * s) hN_pos (rx b), clampIdx (K * s) hN_pos (ry b))
  have hb_box : ∀ b ∈ G, (0 ≤ rx b ∧ rx b < ((K * s : ℕ) : ℝ)) ∧
      (0 ≤ ry b ∧ ry b < ((K * s : ℕ) : ℝ)) := by
    intro b hb
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hm_sR : (m : ℝ) < (s : ℝ) * (s : ℝ) := by exact_mod_cast hm_lt_s2
    have hnorm_lt : Complex.normSq (S b) < (2 * (s : ℝ)) ^ 2 := by nlinarith
    have hre_sq : (S b).re ^ 2 + (S b).im ^ 2 < (2 * (s : ℝ)) ^ 2 := by
      simpa [Complex.normSq_apply, sq] using hnorm_lt
    have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hre_lo : -(2 * (s : ℝ)) < (S b).re := by
      by_contra hle; have hle' : (S b).re ≤ -(2 * (s : ℝ)) := not_lt.mp hle
      nlinarith [sq_nonneg (S b).im]
    have hre_hi : (S b).re < 2 * (s : ℝ) := by
      by_contra hle; have hle' : 2 * (s : ℝ) ≤ (S b).re := not_lt.mp hle
      nlinarith [sq_nonneg (S b).im]
    have him_lo : -(2 * (s : ℝ)) < (S b).im := by
      by_contra hle; have hle' : (S b).im ≤ -(2 * (s : ℝ)) := not_lt.mp hle
      nlinarith [sq_nonneg (S b).re]
    have him_hi : (S b).im < 2 * (s : ℝ) := by
      by_contra hle; have hle' : 2 * (s : ℝ) ≤ (S b).im := not_lt.mp hle
      nlinarith [sq_nonneg (S b).re]
    push_cast
    dsimp [rx, ry]
    refine ⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩
    · have : ((S b).re + 2 * (s : ℝ)) * (K : ℝ) < 4 * (s : ℝ) * (K : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) hK_pos
      linarith
    · have : ((S b).im + 2 * (s : ℝ)) * (K : ℝ) < 4 * (s : ℝ) * (K : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) hK_pos
      linarith
  let diagPairs := (G ×ˢ G).filter (fun p => cell p.1 = cell p.2)
  let coll := Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
    ‖(∑ k, pSign (p.1 k) * w k) - (∑ k, pSign (p.2 k) * w k)‖ ≤ (6 : ℝ) / K)
  have hsub : diagPairs ⊆ coll := by
    intro p hp
    simp only [diagPairs, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hb₁, hb₂⟩, hcell⟩
    dsimp only [coll]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [pSign_eq_bSign]
    change ‖S p.1 - S p.2‖ ≤ (6 : ℝ) / K
    rw [norm_le_iff_normSq_le (by positivity)]
    have hbox₁ := hb_box p.1 hb₁
    have hbox₂ := hb_box p.2 hb₂
    have hcx : (clampIdx (K * s) hN_pos (rx p.1)).val = (clampIdx (K * s) hN_pos (rx p.2)).val :=
      congr_arg (fun q => q.1.val) hcell
    have hcy : (clampIdx (K * s) hN_pos (ry p.1)).val = (clampIdx (K * s) hN_pos (ry p.2)).val :=
      congr_arg (fun q => q.2.val) hcell
    rw [clampIdx_val_of_bounds hN_pos hbox₁.1.1 hbox₁.1.2,
        clampIdx_val_of_bounds hN_pos hbox₂.1.1 hbox₂.1.2] at hcx
    rw [clampIdx_val_of_bounds hN_pos hbox₁.2.1 hbox₁.2.2,
        clampIdx_val_of_bounds hN_pos hbox₂.2.1 hbox₂.2.2] at hcy
    have hfx1 : rx p.1 < (⌊rx p.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (rx p.1)
    have hfx2 : (⌊rx p.2⌋₊ : ℝ) ≤ rx p.2 := Nat.floor_le hbox₂.1.1
    have hfx3 : rx p.2 < (⌊rx p.2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (rx p.2)
    have hfx4 : (⌊rx p.1⌋₊ : ℝ) ≤ rx p.1 := Nat.floor_le hbox₁.1.1
    have hcxR : (⌊rx p.1⌋₊ : ℝ) = (⌊rx p.2⌋₊ : ℝ) := by exact_mod_cast hcx
    have hrx_diff1 : rx p.1 - rx p.2 ≤ 1 := by linarith
    have hrx_diff2 : -1 ≤ rx p.1 - rx p.2 := by linarith
    have hfy1 : ry p.1 < (⌊ry p.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (ry p.1)
    have hfy2 : (⌊ry p.2⌋₊ : ℝ) ≤ ry p.2 := Nat.floor_le hbox₂.2.1
    have hfy3 : ry p.2 < (⌊ry p.2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (ry p.2)
    have hfy4 : (⌊ry p.1⌋₊ : ℝ) ≤ ry p.1 := Nat.floor_le hbox₁.2.1
    have hcyR : (⌊ry p.1⌋₊ : ℝ) = (⌊ry p.2⌋₊ : ℝ) := by exact_mod_cast hcy
    have hry_diff1 : ry p.1 - ry p.2 ≤ 1 := by linarith
    have hry_diff2 : -1 ≤ ry p.1 - ry p.2 := by linarith
    have hx_id : ((S p.1).re - (S p.2).re) * (K : ℝ) = 4 * (rx p.1 - rx p.2) := by
      dsimp [rx]; ring
    have hy_id : ((S p.1).im - (S p.2).im) * (K : ℝ) = 4 * (ry p.1 - ry p.2) := by
      dsimp [ry]; ring
    have hx_sq : (((S p.1).re - (S p.2).re) * (K : ℝ)) ^ 2 ≤ 16 := by
      rw [hx_id]; nlinarith
    have hy_sq : (((S p.1).im - (S p.2).im) * (K : ℝ)) ^ 2 ≤ 16 := by
      rw [hy_id]; nlinarith
    have hsum_sq : Complex.normSq (S p.1 - S p.2) * (K : ℝ) ^ 2 ≤ 36 := by
      have : Complex.normSq (S p.1 - S p.2) * (K : ℝ) ^ 2 =
          (((S p.1).re - (S p.2).re) * (K : ℝ)) ^ 2 +
          (((S p.1).im - (S p.2).im) * (K : ℝ)) ^ 2 := by
        simp [Complex.normSq_apply]; ring
      linarith
    have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hK_pos
    rw [div_pow]
    exact (le_div_iff₀ hK2_pos).mpr (by norm_num at *; linarith)
  have hcs_nat : G.card ^ 2 ≤ Fintype.card (Fin (K * s) × Fin (K * s)) * diagPairs.card :=
    card_sq_le_card_mul_diag G cell
  have hCells_card : Fintype.card (Fin (K * s) × Fin (K * s)) ≤ 4 * K ^ 2 * m := by
    have hcard_eq : Fintype.card (Fin (K * s) × Fin (K * s)) = (K * s) * (K * s) := by simp
    rw [hcard_eq]
    calc (K * s) * (K * s) = K ^ 2 * (s * s) := by ring
      _ ≤ K ^ 2 * (4 * m) := Nat.mul_le_mul_left (K ^ 2) hs2_le_4m
      _ = 4 * K ^ 2 * m := by ring
  have hdiag_le_coll : diagPairs.card ≤ coll.card := Finset.card_le_card hsub
  have hnat_bound : G.card ^ 2 ≤ (4 * K ^ 2 * m) * coll.card :=
    hcs_nat.trans (Nat.mul_le_mul hCells_card hdiag_le_coll)
  have hreal_bound : (G.card : ℝ) ^ 2 ≤ (4 * (K : ℝ) ^ 2 * (m : ℝ)) * (coll.card : ℝ) := by
    exact_mod_cast hnat_bound
  have hpow2 : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [pow_mul', sq]
  have hpow_le : ((2 : ℝ) ^ m) ^ 2 ≤ (2 * (G.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hG_half 2
  nlinarith

/-- **HJNS24 Proposition 2.1 (Division-Free Multiplicative Form):** -/
theorem prop_2_1_paired_mul {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (u v : Fin m → ℂ) (hu : ∀ k, Complex.normSq (u k) = 1) (hv : ∀ k, Complex.normSq (v k) = 1)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hdiff : (∑ k : Fin m, Complex.normSq (u k - v k)) ≤ b ^ 2 - c) :
    (c / (16 * (K : ℝ) ^ 2 * b ^ 2)) * (2 : ℝ) ^ (2 * m) ≤
      (m : ℝ) * ((boolGood (pairVec u v) ((6 : ℝ) / K + b)).card : ℝ) := by
  let w : Fin m → ℂ := fun k => (u k + v k) / 2
  have hw_le : ∀ k, Complex.normSq (w k) ≤ 1 := by
    intro k
    have hpar := normSq_add_normSq_sub (u k) (v k)
    rw [hu k, hv k] at hpar
    have hdiv : Complex.normSq (w k) = Complex.normSq (u k + v k) / 4 := by
      dsimp [w]; rw [Complex.normSq_div, Complex.normSq_ofNat]; norm_num
    have hnn : 0 ≤ Complex.normSq (u k - v k) := Complex.normSq_nonneg _
    linarith
  have hcoll := two_copy_collision_bound hm hK w hw_le
  let M : ℕ := ⌈(c / b ^ 2) * (2 : ℝ) ^ m⌉₊
  have hM_sub : ∀ b₁ b₂ : Fin m → Bool,
      M ≤ (Finset.univ.filter (fun b₃ : Fin m → Bool =>
        ‖∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0‖ ≤ b)).card := by
    intro b₁ b₂
    let d : Fin m → ℂ := fun k => if b₁ k = b₂ k then u k - v k else 0
    have hd_sum : (∑ k, Complex.normSq (d k)) ≤ b ^ 2 - c := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans hdiff
      dsimp [d]; split_ifs
      · exact le_rfl
      · simp [Complex.normSq_nonneg]
    have hmark := markov_bSign_normSq_le d (sq_pos_of_pos hb) hd_sum
    have hfilt_eq : (Finset.univ.filter (fun b₃ : Fin m → Bool =>
          Complex.normSq (∑ k, bSign (b₃ k) * d k) ≤ b ^ 2)) =
        (Finset.univ.filter (fun b₃ : Fin m → Bool =>
          ‖∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0‖ ≤ b)) := by
      ext b₃
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, norm_le_iff_normSq_le (le_of_lt hb)]
      have hterm : (∑ k, bSign (b₃ k) * d k) =
          ∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [d]; split_ifs <;> simp [pSign_eq_bSign]
      rw [hterm]
    rw [hfilt_eq] at hmark
    exact Nat.ceil_le.mpr hmark
  have hcoup := pairing_coupling_card_bound u v ((6 : ℝ) / K) b hM_sub
  rw [boolGood_pairVec_card_eq] at hcoup
  have hcoup_R : ((Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
        ‖(∑ k, pSign (p.1 k) * w k) - (∑ k, pSign (p.2 k) * w k)‖ ≤ (6 : ℝ) / K)).card : ℝ) *
      (M : ℝ) ≤ (2 : ℝ) ^ m * ((boolGood (pairVec u v) ((6 : ℝ) / K + b)).card : ℝ) := by
    exact_mod_cast hcoup
  have hM_ge : (c / b ^ 2) * (2 : ℝ) ^ m ≤ (M : ℝ) := Nat.le_ceil _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfac_pos : (0 : ℝ) < 16 * (K : ℝ) ^ 2 * (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let C_coll : ℝ := ((Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
      ‖(∑ k, pSign (p.1 k) * w k) - (∑ k, pSign (p.2 k) * w k)‖ ≤ (6 : ℝ) / K)).card : ℝ)
  let P_good : ℝ := ((boolGood (pairVec u v) ((6 : ℝ) / K + b)).card : ℝ)
  have hstep1 : (c / b ^ 2) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) ≤
      (16 * (K : ℝ) ^ 2 * (m : ℝ)) * (C_coll * (M : ℝ)) := by
    have hM_pos : 0 ≤ (c / b ^ 2) * (2 : ℝ) ^ m := by positivity
    calc (c / b ^ 2) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m)
        ≤ (M : ℝ) * ((16 * (K : ℝ) ^ 2 * (m : ℝ)) * C_coll) :=
          mul_le_mul hM_ge hcoll (by positivity) (le_trans hM_pos hM_ge)
      _ = (16 * (K : ℝ) ^ 2 * (m : ℝ)) * (C_coll * (M : ℝ)) := by ring
  have hstep2 : (16 * (K : ℝ) ^ 2 * (m : ℝ)) * (C_coll * (M : ℝ)) ≤
      (16 * (K : ℝ) ^ 2 * (m : ℝ)) * ((2 : ℝ) ^ m * P_good) :=
    mul_le_mul_of_nonneg_left hcoup_R (le_of_lt hfac_pos)
  have hstep3 : (2 : ℝ) ^ m * ((c / (16 * (K : ℝ) ^ 2 * b ^ 2)) * (2 : ℝ) ^ (2 * m)) ≤
      (2 : ℝ) ^ m * ((m : ℝ) * P_good) := by
    have hK2b2_ne : (16 * (K : ℝ) ^ 2 * b ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hdiv_le : ((c / b ^ 2) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m)) / (16 * (K : ℝ) ^ 2) ≤
        ((16 * (K : ℝ) ^ 2 * (m : ℝ)) * ((2 : ℝ) ^ m * P_good)) / (16 * (K : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (hstep1.trans hstep2) (by positivity)
    have hlhs : ((c / b ^ 2) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m)) / (16 * (K : ℝ) ^ 2) =
        (2 : ℝ) ^ m * ((c / (16 * (K : ℝ) ^ 2 * b ^ 2)) * (2 : ℝ) ^ (2 * m)) := by
      field_simp
    have hrhs : ((16 * (K : ℝ) ^ 2 * (m : ℝ)) * ((2 : ℝ) ^ m * P_good)) / (16 * (K : ℝ) ^ 2) =
        (2 : ℝ) ^ m * ((m : ℝ) * P_good) := by
      have h16K : (16 * (K : ℝ) ^ 2) ≠ 0 := ne_of_gt (by positivity)
      field_simp [h16K]
    rwa [hlhs, hrhs] at hdiv_le
  exact le_of_mul_le_mul_left hstep3 h2m_pos

/-- Concrete Regime I (`r = 1`): `∑ ‖u_k - v_k‖² ≤ 4/5` gives `c_one * 2^(2m) ≤ m * card(≤ 1)`. -/
noncomputable def cBallOne : ℝ := (41 / 400) / (16 * (120 : ℝ) ^ 2 * (19 / 20) ^ 2)

lemma cBallOne_pos : 0 < cBallOne := by unfold cBallOne; positivity

lemma paired_bound_ball_one {m : ℕ} (hm : 1 ≤ m) (u v : Fin m → ℂ)
    (hu : ∀ k, Complex.normSq (u k) = 1) (hv : ∀ k, Complex.normSq (v k) = 1)
    (hdiff : (∑ k : Fin m, Complex.normSq (u k - v k)) ≤ 4 / 5) :
    cBallOne * (2 : ℝ) ^ (2 * m) ≤ (m : ℝ) * ((boolGood (pairVec u v) 1).card : ℝ) := by
  have hb2 : (4 : ℝ) / 5 ≤ (19 / 20 : ℝ) ^ 2 - 41 / 400 := by norm_num
  have h := prop_2_1_paired_mul hm (K := 120) (by norm_num) u v hu hv
    (b := 19 / 20) (c := 41 / 400) (by norm_num) (by norm_num) (hdiff.trans hb2)
  have hr : (6 : ℝ) / (120 : ℕ) + 19 / 20 = 1 := by norm_num
  rw [hr] at h
  exact h

/-- Concrete Regime II (`r = √2`): `∑ ‖u_k - v_k‖² ≤ 2 - 1/16000` gives `c_far * 2^(2m) ≤ m * card(≤ √2)`. -/
noncomputable def cBallSqrt2 : ℝ :=
  (1 / 50000) / (16 * (600000 : ℝ) ^ 2 * (√2 - 1 / 100000) ^ 2)

lemma sqrt2_gt_one_tenth : (1 : ℝ) / 100000 < √2 := by
  have h1 : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma cBallSqrt2_pos : 0 < cBallSqrt2 := by
  unfold cBallSqrt2
  have hsub : 0 < √2 - 1 / 100000 := sub_pos.mpr sqrt2_gt_one_tenth
  positivity

lemma paired_bound_ball_sqrt2 {m : ℕ} (hm : 1 ≤ m) (u v : Fin m → ℂ)
    (hu : ∀ k, Complex.normSq (u k) = 1) (hv : ∀ k, Complex.normSq (v k) = 1)
    (hdiff : (∑ k : Fin m, Complex.normSq (u k - v k)) ≤ 2 - 1 / 16000) :
    cBallSqrt2 * (2 : ℝ) ^ (2 * m) ≤ (m : ℝ) * ((boolGood (pairVec u v) √2).card : ℝ) := by
  have hsqrt2_lt : √2 < 3 / 2 := by
    have hsq : (√2) ^ 2 < ((3 : ℝ) / 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hb2 : (2 : ℝ) - 1 / 16000 ≤ (√2 - 1 / 100000) ^ 2 - 1 / 50000 := by
    have h2 : (√2 - 1 / 100000) ^ 2 = 2 - 2 * √2 / 100000 + (1 / 100000) ^ 2 := by
      calc (√2 - 1 / 100000) ^ 2 = (√2) ^ 2 - 2 * √2 / 100000 + (1 / 100000) ^ 2 := by ring
        _ = 2 - 2 * √2 / 100000 + (1 / 100000) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    linarith
  have h := prop_2_1_paired_mul hm (K := 600000) (by norm_num) u v hu hv
    (b := √2 - 1 / 100000) (c := 1 / 50000) (sub_pos.mpr sqrt2_gt_one_tenth) (by norm_num)
    (hdiff.trans hb2)
  have hr : (6 : ℝ) / (600000 : ℕ) + (√2 - 1 / 100000) = √2 := by push_cast; ring
  rw [hr] at h
  exact h

/-! ### 3. `ℕ`-Indexed Semicircle Chains and Even/Odd Pair Bijections -/

lemma nat_re_antitone_of_step (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → (f (k + 1)).re ≤ (f k).re) :
    (f b).re ≤ (f a).re := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ d had ih =>
    exact (hstep d had (Nat.lt_succ_self d)).trans (ih fun k hak hkd => hstep k hak (Nat.lt_succ_of_lt hkd))

lemma nat_chain_normSq_le (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b)
    (hnorm : ∀ k, a ≤ k → k ≤ b → Complex.normSq (f k) = 1)
    (him : ∀ k, a ≤ k → k ≤ b → 0 ≤ (f k).im)
    (hstep : ∀ k, a ≤ k → k < b → (f (k + 1)).re ≤ (f k).re) :
    (∑ k ∈ Finset.Ico a b, Complex.normSq (f k - f (k + 1))) ≤ Complex.normSq (f a - f b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ d had ih =>
    rw [Finset.sum_Ico_succ_top had]
    have ih' := ih (fun k h1 h2 => hnorm k h1 (Nat.le_succ_of_le h2))
      (fun k h1 h2 => him k h1 (Nat.le_succ_of_le h2))
      (fun k h1 h2 => hstep k h1 (Nat.lt_succ_of_lt h2))
    have hre_ad : (f d).re ≤ (f a).re :=
      nat_re_antitone_of_step f had (fun k h1 h2 => hstep k h1 (Nat.lt_succ_of_lt h2))
    have hob := semicircle_obtuse_normSq_le
      (hnorm a le_rfl (Nat.le_succ_of_le had))
      (hnorm d had (Nat.le_succ d))
      (hnorm (d + 1) (Nat.le_succ_of_le had) le_rfl)
      (him a le_rfl (Nat.le_succ_of_le had))
      (him d had (Nat.le_succ d))
      (him (d + 1) (Nat.le_succ_of_le had) le_rfl)
      hre_ad (hstep d had (Nat.lt_succ_self d))
    linarith

lemma sum_range_two_mul_even_odd (m : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, g (2 * j)) + (∑ j ∈ Finset.range m, g (2 * j + 1)) =
      ∑ k ∈ Finset.range (2 * m), g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Standard even-odd pairing equivalence `Fin (2 * m) ≃ Fin (2 * m)` matching `pairVec`. -/
def stdPairPerm (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) :=
  let interleave : Sum (Fin m) (Fin m) ≃ Fin (2 * m) :=
    { toFun := fun x => match x with
        | Sum.inl j => ⟨2 * j.val, by omega⟩
        | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
      invFun := fun y => if y.val % 2 = 0
        then Sum.inl ⟨y.val / 2, by omega⟩
        else Sum.inr ⟨y.val / 2, by omega⟩
      left_inv := fun x => by
        rcases x with j | j
        · have hev : (2 * j.val) % 2 = 0 := by omega
          simp [hev]
        · have hodd : (2 * j.val + 1) % 2 = 1 := by omega
          simp only [hodd, one_ne_zero, ↓reduceIte]
          exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun y => by
        by_cases hy : y.val % 2 = 0 <;> simp [hy] <;> ext <;> simp <;> omega }
  (pairSumEquiv m).symm.trans interleave

lemma pairVec_eq_stdPairPerm {m : ℕ} (v : Fin (2 * m) → ℂ) :
    pairVec (fun j : Fin m => v ⟨2 * j.val, by omega⟩)
            (fun j : Fin m => v ⟨2 * j.val + 1, by omega⟩) =
      fun x => bSign true * v (stdPairPerm m x) := by
  ext x
  simp only [pairVec, stdPairPerm, Equiv.trans_apply, bSign, ↓reduceIte, one_mul]
  rcases h : (pairSumEquiv m).symm x with j | j <;> rfl

/-- Shifted cyclic pairing `(1,2), (3,4), ..., (2m-1, -v 0)` when `v 0 = 1`. -/
def shiftPairPerm (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) ≃ Fin (2 * m) :=
  let shiftEquiv : Sum (Fin m) (Fin m) ≃ Fin (2 * m) :=
    { toFun := fun x => match x with
        | Sum.inl j => ⟨2 * j.val + 1, by omega⟩
        | Sum.inr j => ⟨(2 * j.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
      invFun := fun y =>
        if y.val % 2 = 1 then Sum.inl ⟨y.val / 2, by omega⟩
        else if y.val = 0 then Sum.inr ⟨m - 1, by omega⟩
        else Sum.inr ⟨y.val / 2 - 1, by omega⟩
      left_inv := fun x => by
        rcases x with j | j
        · have hodd : (2 * j.val + 1) % 2 = 1 := by omega
          simp only [hodd, ↓reduceIte]
          exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
        · by_cases hlast : j.val + 1 = m
          · have hmod : (2 * j.val + 2) % (2 * m) = 0 := by
              have : 2 * j.val + 2 = 2 * m := by omega
              rw [this, Nat.mod_self]
            simp only [hmod, Nat.zero_mod, zero_ne_one, ↓reduceIte]
            exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
          · have hlt : 2 * j.val + 2 < 2 * m := by omega
            have hmod : (2 * j.val + 2) % (2 * m) = 2 * j.val + 2 := Nat.mod_eq_of_lt hlt
            have hev : (2 * j.val + 2) % 2 = 0 := by omega
            have hne0 : 2 * j.val + 2 ≠ 0 := by omega
            simp only [hmod, hev, zero_ne_one, hne0, ↓reduceIte]
            exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun y => by
        by_cases hodd : y.val % 2 = 1
        · simp [hodd]; ext; simp; omega
        · by_cases hy0 : y.val = 0
          · simp [hy0]
            have : 2 * (m - 1) + 2 = 2 * m := by omega
            ext; simp [this, hy0]
          · simp [hodd, hy0]
            have hlt : 2 * (y.val / 2 - 1) + 2 < 2 * m := by omega
            ext; simp [Nat.mod_eq_of_lt hlt]; omega }
  (pairSumEquiv m).symm.trans shiftEquiv

def shiftPairSign (m : ℕ) : Fin (2 * m) → Bool :=
  fun x => match (pairSumEquiv m).symm x with
    | Sum.inl _ => true
    | Sum.inr j => decide (j.val + 1 < m)

lemma pairVec_eq_shiftPairPerm {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m) → ℂ) (hv0 : v ⟨0, by omega⟩ = 1) :
    pairVec (fun j : Fin m => v ⟨2 * j.val + 1, by omega⟩)
            (fun j : Fin m => if hj : j.val + 1 < m then v ⟨2 * j.val + 2, by omega⟩ else -1) =
      fun x => bSign (shiftPairSign m x) * v (shiftPairPerm m hm x) := by
  ext x
  simp only [pairVec, shiftPairPerm, shiftPairSign, Equiv.trans_apply]
  rcases h : (pairSumEquiv m).symm x with j | j
  · simp [bSign]
  · dsimp only
    by_cases hj : j.val + 1 < m
    · have hlt : 2 * j.val + 2 < 2 * m := by omega
      simp [hj, bSign, Nat.mod_eq_of_lt hlt]
    · have heq : 2 * j.val + 2 = 2 * m := by omega
      simp [hj, bSign, heq, hv0]

end Erdos395
