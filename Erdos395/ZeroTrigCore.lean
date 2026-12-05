/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 395: Zero-Trigonometry Algebraic & Geometric Core + `variants.one`

Clean-room Lean 4 formalization of:
1. `Erdos395.erdos_395.variants.one` (Carnielli–Carolino 2011 counterexample at radius `1`).
2. Exact Boolean-cube to `signedSumCount` bridge.
3. Second-moment orthogonality and subsequence Markov bound (HJNS24 Lemma 2.5).
4. **Zero-Trigonometry 2D Geometry for HJNS24** (replacing `arg`, `sin`, `cos`, `arcsin(0.1)`,
   and `7π/24` with `Re(z)` semicircle sorting, orthogonal sum/difference bases `p = u + v`,
   `q = u - v`, and Pythagorean rational threshold `3/5`):
   - `semicircle_det_nonneg` & `semicircle_obtuse_normSq_le` (HJNS24 Lemma 3.2),
   - `semicircle_chain_normSq_le` (HJNS24 Lemma 3.1 / 3.2),
   - `three_far_chord_sum_le` (HJNS24 Lemma 3.5 stability gap),
   - `orthogonal_pair_sign_step` (Unified HJNS24 Lemma 3.7 + Claim 3.11),
   - `two_step_absorb_ball_one` & `three_step_absorb_ball_sqrt2` (HJNS24 Lemma 3.7 & Prop 3.10(b)),
   - `short_arc_or_far_pair` (HJNS24 Claim 3.12 with rational cosine `3/5`).
-/

namespace Erdos395

open scoped BigOperators

/-! ### 1. Complete Proof of `erdos_395.variants.one` (Carnielli–Carolino 2011) -/

theorem variants_one_proof : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n := by
  rintro ⟨c, hc, h⟩
  let z₂ : Fin 2 → ℂ := fun i => if i = 0 then 1 else Complex.I
  have hz₂ : ∀ i, ‖z₂ i‖ = 1 := by
    intro i; fin_cases i <;> simp [z₂]
  have h2 := h 2 (by norm_num) z₂ hz₂
  have hzero : signedSumCount z₂ 1 = 0 := by
    unfold signedSumCount
    have hemp : {ε : Fin 2 → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z₂ i‖ ≤ 1} = ∅ := by
      ext ε
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
      intro hε hnorm
      have h0 := hε 0
      have h1 := hε 1
      have hsum : (∑ i : Fin 2, (ε i : ℂ) * z₂ i) = (ε 0 : ℂ) + (ε 1 : ℂ) * Complex.I := by
        simp [z₂, Fin.sum_univ_two]
      rw [hsum] at hnorm
      have hsq : Complex.normSq ((ε 0 : ℂ) + (ε 1 : ℂ) * Complex.I) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg ((ε 0 : ℂ) + (ε 1 : ℂ) * Complex.I)]
      have hre : ((ε 0 : ℂ) + (ε 1 : ℂ) * Complex.I).re = ε 0 := by simp
      have him : ((ε 0 : ℂ) + (ε 1 : ℂ) * Complex.I).im = ε 1 := by simp
      rw [Complex.normSq_apply, hre, him] at hsq
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        (rw [h0, h1] at hsq; norm_num at hsq)
    rw [hemp, Set.ncard_empty]
  rw [hzero] at h2
  norm_num at h2
  linarith

/-! ### 2. Boolean Sign Cube Bridge & Rademacher Second Moment (HJNS24 Lemma 2.5) -/

def bSignInt (b : Bool) : ℤ := if b then 1 else -1
def bSign (b : Bool) : ℂ := if b then 1 else -1

@[simp] lemma bSign_cast (b : Bool) : ((bSignInt b : ℤ) : ℂ) = bSign b := by
  cases b <;> simp [bSignInt, bSign]

/-- Exact cardinality bridge between `Fin n → Bool` filter and `signedSumCount`. -/
theorem card_boolCube_eq_signedSumCount {n : ℕ} (z : Fin n → ℂ) (r : ℝ)
    [DecidablePred (fun b : Fin n → Bool => ‖∑ i, bSign (b i) * z i‖ ≤ r)] :
    (Finset.univ.filter (fun b : Fin n → Bool => ‖∑ i, bSign (b i) * z i‖ ≤ r)).card =
      signedSumCount z r := by
  unfold signedSumCount
  let f : (Fin n → Bool) → (Fin n → ℤ) := fun b i => bSignInt (b i)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    funext i
    have hi := congrFun h i
    dsimp [f, bSignInt] at hi
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all
  have himg : (f '' {b : Fin n → Bool | ‖∑ i, bSign (b i) * z i‖ ≤ r}) =
      {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ r} := by
    ext ε
    simp only [Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨fun i => by cases b i <;> simp [f, bSignInt], ?_⟩
      simpa [f] using hb
    · rintro ⟨hε, hnorm⟩
      refine ⟨fun i => decide (ε i = 1), ?_, ?_⟩
      · have hsum : (∑ i, bSign (decide (ε i = 1)) * z i) = ∑ i, (ε i : ℂ) * z i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hε i with hi | hi <;> simp [hi, bSign]
        rwa [hsum]
      · funext i
        rcases hε i with hi | hi <;> simp [f, bSignInt, hi]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]
  have hfin : ({b : Fin n → Bool | ‖∑ i, bSign (b i) * z i‖ ≤ r}) =
      ((Finset.univ.filter (fun b : Fin n → Bool => ‖∑ i, bSign (b i) * z i‖ ≤ r) : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    ext b; simp
  rw [hfin, Set.ncard_coe_finset]

lemma normSq_add_normSq_sub (a b : ℂ) :
    Complex.normSq (a + b) + Complex.normSq (a - b) = 2 * Complex.normSq a + 2 * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Explicit head-tail equivalence on `Fin (m + 1) → Bool`. -/
def boolFinConsEquiv (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

/-- Exact Rademacher orthogonality: `∑_{b} normSq (∑_i b_i w_i) = 2^m ∑_i normSq w_i`. -/
theorem sum_normSq_bSign {m : ℕ} (w : Fin m → ℂ) :
    (∑ b : Fin m → Bool, Complex.normSq (∑ i, bSign (b i) * w i)) =
      (2 : ℝ) ^ m * ∑ i, Complex.normSq (w i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Equiv.sum_comp (boolFinConsEquiv m)]
    have hsplit : ∀ p : Bool × (Fin m → Bool),
        Complex.normSq (∑ i : Fin (m + 1), bSign (boolFinConsEquiv m p i) * w i) =
        Complex.normSq (bSign p.1 * w 0 + ∑ i : Fin m, bSign (p.2 i) * w i.succ) := by
      intro p
      rw [Fin.sum_univ_succ]; rfl
    rw [Finset.sum_congr rfl fun p _ => hsplit p, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib]
    have hpar : ∀ s : Fin m → Bool,
        Complex.normSq (bSign true * w 0 + ∑ i : Fin m, bSign (s i) * w i.succ) +
        Complex.normSq (bSign false * w 0 + ∑ i : Fin m, bSign (s i) * w i.succ) =
        2 * Complex.normSq (∑ i : Fin m, bSign (s i) * w i.succ) + 2 * Complex.normSq (w 0) := by
      intro s
      let S := ∑ i : Fin m, bSign (s i) * w i.succ
      have h1 : bSign true * w 0 + S = S + w 0 := by simp [bSign]; ring
      have h2 : bSign false * w 0 + S = S - w 0 := by simp [bSign]; ring
      rw [h1, h2]
      exact normSq_add_normSq_sub S (w 0)
    rw [Finset.sum_congr rfl fun s _ => hpar s, Finset.sum_add_distrib]
    have h1sum : (∑ s : Fin m → Bool, 2 * Complex.normSq (∑ i : Fin m, bSign (s i) * w i.succ)) =
        2 * ∑ s : Fin m → Bool, Complex.normSq (∑ i : Fin m, bSign (s i) * w i.succ) :=
      (Finset.mul_sum Finset.univ _ 2).symm
    have hconst : (∑ _x : Fin m → Bool, 2 * Complex.normSq (w 0)) = (2 : ℝ) ^ m * (2 * Complex.normSq (w 0)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
    rw [h1sum, hconst, ih (fun i : Fin m => w i.succ), Fin.sum_univ_succ]
    ring

/-- HJNS24 Lemma 2.5 (Markov subsequence concentration). -/
theorem markov_bSign_normSq_le {m : ℕ} (w : Fin m → ℂ) {B c : ℝ}
    (hB : 0 < B) (hsum : (∑ i, Complex.normSq (w i)) ≤ B - c)
    [DecidablePred (fun b : Fin m → Bool => Complex.normSq (∑ i, bSign (b i) * w i) ≤ B)] :
    (c / B) * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter (fun b : Fin m → Bool => Complex.normSq (∑ i, bSign (b i) * w i) ≤ B)).card : ℝ) := by
  let P : (Fin m → Bool) → Prop := fun b => Complex.normSq (∑ i, bSign (b i) * w i) ≤ B
  let good := Finset.univ.filter P
  let bad := Finset.univ.filter (fun b => ¬ P b)
  have hpart : good.card + bad.card = 2 ^ m := by
    have := Finset.card_filter_add_card_filter_not P (s := Finset.univ)
    simpa [good, bad, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using this
  have hbad_bound : (bad.card : ℝ) * B ≤ ∑ b ∈ bad, Complex.normSq (∑ i, bSign (b i) * w i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' : ¬ P b := (Finset.mem_filter.mp hb).2
    dsimp [P] at hb'
    linarith
  have hsub_sum : (∑ b ∈ bad, Complex.normSq (∑ i, bSign (b i) * w i)) ≤
      ∑ b : Fin m → Bool, Complex.normSq (∑ i, bSign (b i) * w i) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun b => Complex.normSq_nonneg _
  have htot := sum_normSq_bSign w
  have hineq : (bad.card : ℝ) * B ≤ (2 : ℝ) ^ m * (B - c) := by
    calc (bad.card : ℝ) * B ≤ ∑ b : Fin m → Bool, Complex.normSq (∑ i, bSign (b i) * w i) :=
          hbad_bound.trans hsub_sum
      _ = (2 : ℝ) ^ m * ∑ i, Complex.normSq (w i) := htot
      _ ≤ (2 : ℝ) ^ m * (B - c) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hgood_bad : (bad.card : ℝ) = (2 : ℝ) ^ m - (good.card : ℝ) := by
    have hcast : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hpart
    linarith
  rw [hgood_bad] at hineq
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  nlinarith

/-! ### 3. Zero-Trigonometry Planar Geometry (HJNS24 Lemmas 3.1, 3.2, 3.5, 3.7, 3.10–3.12) -/

def cDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def cDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma normSq_sub_eq_cDot (u v : ℂ) :
    Complex.normSq (u - v) = Complex.normSq u + Complex.normSq v - 2 * cDot u v := by
  simp only [Complex.normSq_apply, cDot, Complex.sub_re, Complex.sub_im]; ring

lemma normSq_add_eq_cDot (u v : ℂ) :
    Complex.normSq (u + v) = Complex.normSq u + Complex.normSq v + 2 * cDot u v := by
  simp only [Complex.normSq_apply, cDot, Complex.add_re, Complex.add_im]; ring

/-- Brahmagupta–Fibonacci identity for unit complex numbers: `(cDot u v)^2 + (cDet u v)^2 = 1`. -/
lemma brahmagupta_unit {u v : ℂ} (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    (cDot u v) ^ 2 + (cDet u v) ^ 2 = 1 := by
  calc (cDot u v) ^ 2 + (cDet u v) ^ 2
      = (u.re * u.re + u.im * u.im) * (v.re * v.re + v.im * v.im) := by dsimp [cDot, cDet]; ring
    _ = Complex.normSq u * Complex.normSq v := by simp [Complex.normSq_apply]
    _ = 1 := by rw [hu, hv]; ring

/-- Frame expansion of `cDot u w` relative to a unit reference vector `v`. -/
lemma cDot_frame_unit {v u w : ℂ} (hv : Complex.normSq v = 1) :
    cDot u w = cDot u v * cDot w v - cDet u v * cDet v w := by
  calc cDot u w = 1 * cDot u w := (one_mul _).symm
    _ = Complex.normSq v * cDot u w := by rw [hv]
    _ = (v.re * v.re + v.im * v.im) * (u.re * w.re + u.im * w.im) := by simp [Complex.normSq_apply, cDot]
    _ = cDot u v * cDot w v - cDet u v * cDet v w := by dsimp [cDot, cDet]; ring

/-- Frame expansion of `cDet u w` relative to a unit reference vector `v`. -/
lemma cDet_frame_unit {v u w : ℂ} (hv : Complex.normSq v = 1) :
    cDet u w = cDot u v * cDet v w + cDot w v * cDet u v := by
  calc cDet u w = 1 * cDet u w := (one_mul _).symm
    _ = Complex.normSq v * cDet u w := by rw [hv]
    _ = (v.re * v.re + v.im * v.im) * (u.re * w.im - u.im * w.re) := by simp [Complex.normSq_apply, cDet]
    _ = cDot u v * cDet v w + cDot w v * cDet u v := by dsimp [cDot, cDet]; ring

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  have hgt : y < x := lt_of_not_ge hlt
  have hsq : y ^ 2 < x ^ 2 := by nlinarith
  linarith

/-- On the upper unit semicircle (`0 ≤ im`), decreasing real part implies `0 ≤ cDet u v`. -/
lemma semicircle_det_nonneg {u v : ℂ}
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hu_im : 0 ≤ u.im) (hv_im : 0 ≤ v.im) (hre : v.re ≤ u.re) :
    0 ≤ cDet u v := by
  simp only [Complex.normSq_apply] at hu hv
  unfold cDet
  by_cases h2 : 0 ≤ v.re
  · have hu_re : 0 ≤ u.re := le_trans h2 hre
    have him_sq : u.im ^ 2 ≤ v.im ^ 2 := by nlinarith
    have him_le : u.im ≤ v.im := le_of_sq_le_sq_nonneg hu_im hv_im him_sq
    nlinarith
  · have hv_neg : v.re < 0 := lt_of_not_ge h2
    by_cases hu_pos : 0 ≤ u.re
    · nlinarith
    · have hu_neg : u.re < 0 := lt_of_not_ge hu_pos
      have him_sq : v.im ^ 2 ≤ u.im ^ 2 := by nlinarith
      have him_le : v.im ≤ u.im := le_of_sq_le_sq_nonneg hv_im hu_im him_sq
      nlinarith

/-- **HJNS24 Lemma 3.2 (Obtuse Triangle Monotonicity, Zero-Trigonometry Proof):** -/
theorem semicircle_obtuse_normSq_le {u v w : ℂ}
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) (hw : Complex.normSq w = 1)
    (hu_im : 0 ≤ u.im) (hv_im : 0 ≤ v.im) (hw_im : 0 ≤ w.im)
    (huv : v.re ≤ u.re) (hvw : w.re ≤ v.re) :
    Complex.normSq (u - v) + Complex.normSq (v - w) ≤ Complex.normSq (u - w) := by
  rw [normSq_sub_eq_cDot u v, normSq_sub_eq_cDot v w, normSq_sub_eq_cDot u w, hu, hv, hw]
  let A1 := cDot u v
  let B1 := cDet u v
  let A3 := cDot w v
  let B3 := cDet v w
  have hB1 : 0 ≤ B1 := semicircle_det_nonneg hu hv hu_im hv_im huv
  have hB3 : 0 ≤ B3 := semicircle_det_nonneg hv hw hv_im hw_im hvw
  have hD : 0 ≤ cDet u w := semicircle_det_nonneg hu hw hu_im hw_im (hvw.trans huv)
  have hid_uw : cDot u w = A1 * A3 - B1 * B3 := cDot_frame_unit hv
  have hid_det : cDet u w = A1 * B3 + A3 * B1 := cDet_frame_unit hv
  have hB1_sq : B1 ^ 2 = 1 - A1 ^ 2 := by linarith [brahmagupta_unit hu hv]
  have hB3_sq : B3 ^ 2 = 1 - A3 ^ 2 := by
    have hbw := brahmagupta_unit hw hv
    have hanti : cDet w v = -B3 := by dsimp [B3, cDet]; ring
    rw [hanti] at hbw; linarith
  have hA1_le : A1 ≤ 1 := by nlinarith [sq_nonneg B1]
  have hA3_le : A3 ≤ 1 := by nlinarith [sq_nonneg B3]
  suffices hgoal : 0 ≤ B1 * B3 - (1 - A1) * (1 - A3) by
    have hsym : cDot v w = A3 := by dsimp [A3, cDot]; ring
    rw [hsym, hid_uw]; linarith
  by_cases hB1_zero : B1 = 0
  · have hA1_sq : A1 ^ 2 = 1 := by rw [hB1_zero] at hB1_sq; linarith
    rcases sq_eq_one_iff.mp hA1_sq with hA1 | hA1
    · rw [hB1_zero, hA1]; norm_num
    · have hsum0 : Complex.normSq (u + v) = 0 := by rw [normSq_add_eq_cDot, hu, hv]; change 1 + 1 + 2 * A1 = 0; linarith
      have huv_eq : u + v = 0 := Complex.normSq_eq_zero.mp hsum0
      have him_sum : u.im + v.im = 0 := by simpa using congrArg Complex.im huv_eq
      have hre_sum : u.re + v.re = 0 := by simpa using congrArg Complex.re huv_eq
      have huim0 : u.im = 0 := by linarith
      have hvim0 : v.im = 0 := by linarith
      have hvre : v.re = -1 := by
        have hv1 := hv; simp only [Complex.normSq_apply, hvim0] at hv1
        nlinarith
      have hwre : w.re = -1 := by
        have hw1 := hw; simp only [Complex.normSq_apply] at hw1
        nlinarith [sq_nonneg w.im]
      have hwim0 : w.im = 0 := by
        have hw1 := hw; simp only [Complex.normSq_apply, hwre] at hw1
        nlinarith
      have hA3 : A3 = 1 := by dsimp [A3, cDot]; rw [hwre, hvre, hwim0, hvim0]; ring
      rw [hB1_zero, hA3]; norm_num
  · by_cases hB3_zero : B3 = 0
    · have hA3_sq : A3 ^ 2 = 1 := by rw [hB3_zero] at hB3_sq; linarith
      rcases sq_eq_one_iff.mp hA3_sq with hA3 | hA3
      · rw [hB3_zero, hA3]; norm_num
      · have hsum0 : Complex.normSq (w + v) = 0 := by rw [normSq_add_eq_cDot, hw, hv]; change 1 + 1 + 2 * A3 = 0; linarith
        have hwv_eq : w + v = 0 := Complex.normSq_eq_zero.mp hsum0
        have him_sum : w.im + v.im = 0 := by simpa using congrArg Complex.im hwv_eq
        have hre_sum : w.re + v.re = 0 := by simpa using congrArg Complex.re hwv_eq
        have hvim0 : v.im = 0 := by linarith
        have hvre : v.re = 1 := by
          have hv1 := hv; simp only [Complex.normSq_apply, hvim0] at hv1
          nlinarith
        have hure : u.re = 1 := by
          have hu1 := hu; simp only [Complex.normSq_apply] at hu1
          nlinarith [sq_nonneg u.im]
        have huim0 : u.im = 0 := by
          have hu1 := hu; simp only [Complex.normSq_apply, hure] at hu1
          nlinarith
        have hA1 : A1 = 1 := by dsimp [A1, cDot]; rw [hure, hvre, huim0, hvim0]; ring
        rw [hB3_zero, hA1]; norm_num
    · have hB1_pos : 0 < B1 := lt_of_le_of_ne hB1 (Ne.symm hB1_zero)
      have hB3_pos : 0 < B3 := lt_of_le_of_ne hB3 (Ne.symm hB3_zero)
      have hsum_A : 0 ≤ A1 + A3 := by
        by_contra hneg
        have hlt_sum : A1 + A3 < 0 := lt_of_not_ge hneg
        rw [hid_det] at hD
        by_cases hA1_pos : 0 < A1
        · have hA3_neg : A3 < 0 := by linarith
          have hsq_id : (A1 * B3) ^ 2 - (-A3 * B1) ^ 2 = (A1 - A3) * (A1 + A3) := by
            linear_combination A1 ^ 2 * hB3_sq - A3 ^ 2 * hB1_sq
          have hrhs_neg : (A1 - A3) * (A1 + A3) < 0 := mul_neg_of_pos_of_neg (by linarith) hlt_sum
          have hge_term : -A3 * B1 ≤ A1 * B3 := by linarith
          have hsq_ge : (-A3 * B1) ^ 2 ≤ (A1 * B3) ^ 2 := by
            have h0 : 0 ≤ -A3 * B1 := mul_nonneg (by linarith) hB1
            nlinarith
          linarith
        · have hA1_le0 : A1 ≤ 0 := le_of_not_gt hA1_pos
          by_cases hA3_pos : 0 < A3
          · have hsq_id : (A3 * B1) ^ 2 - (-A1 * B3) ^ 2 = (A3 - A1) * (A1 + A3) := by
              linear_combination A3 ^ 2 * hB1_sq - A1 ^ 2 * hB3_sq
            have hrhs_neg : (A3 - A1) * (A1 + A3) < 0 := mul_neg_of_pos_of_neg (by linarith) hlt_sum
            have hge_term : -A1 * B3 ≤ A3 * B1 := by linarith
            have hsq_ge : (-A1 * B3) ^ 2 ≤ (A3 * B1) ^ 2 := by
              have h0 : 0 ≤ -A1 * B3 := mul_nonneg (by linarith) hB3
              nlinarith
            linarith
          · have hA3_le0 : A3 ≤ 0 := le_of_not_gt hA3_pos
            have hboth_nonpos : A1 * B3 + A3 * B1 < 0 := by
              by_cases hA1z : A1 = 0
              · have hA3n : A3 < 0 := by linarith
                rw [hA1z, zero_mul, zero_add]; exact mul_neg_of_neg_of_pos hA3n hB1_pos
              · have hA1n : A1 < 0 := lt_of_le_of_ne hA1_le0 hA1z
                have h1 : A1 * B3 < 0 := mul_neg_of_neg_of_pos hA1n hB3_pos
                have h2 : A3 * B1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA3_le0 hB1
                linarith
            linarith
      have hdiff_sq : (B1 * B3) ^ 2 - ((1 - A1) * (1 - A3)) ^ 2 =
          2 * (1 - A1) * (1 - A3) * (A1 + A3) := by
        linear_combination B3 ^ 2 * hB1_sq + (1 - A1 ^ 2) * hB3_sq
      have hrhs_nn : 0 ≤ 2 * (1 - A1) * (1 - A3) * (A1 + A3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hsum_A
      have hle_prod : (1 - A1) * (1 - A3) ≤ B1 * B3 :=
        le_of_sq_le_sq_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hB1 hB3) (by linarith)
      linarith

private lemma fin_first_ge_last : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    (∀ k : Fin m, f k.succ ≤ f k.castSucc) → f (Fin.last m) ≤ f 0
  | 0, _, _ => le_refl _
  | m + 1, f, hmono => by
    have hind := fin_first_ge_last (fun k : Fin (m + 1) => f k.castSucc) (fun k => hmono k.castSucc)
    have hstep := hmono (Fin.last m)
    rw [Fin.succ_last] at hstep
    exact hstep.trans hind

/-- **HJNS24 Lemma 3.1 / 3.2 Chain Bound:** -/
theorem semicircle_chain_normSq_le : ∀ {m : ℕ} (v : Fin (m + 1) → ℂ),
    (∀ k, Complex.normSq (v k) = 1) →
    (∀ k, 0 ≤ (v k).im) →
    (∀ k : Fin m, (v k.succ).re ≤ (v k.castSucc).re) →
    (∑ k : Fin m, Complex.normSq (v k.castSucc - v k.succ)) ≤ Complex.normSq (v 0 - v (Fin.last m))
  | 0, _, _, _, _ => by simp
  | m + 1, v, hnorm, him, hmono => by
    rw [Fin.sum_univ_castSucc]
    have hind := semicircle_chain_normSq_le (fun k : Fin (m + 1) => v k.castSucc)
      (fun k => hnorm k.castSucc) (fun k => him k.castSucc) (fun k => hmono k.castSucc)
    have h0_ge_penult : (v (Fin.last m).castSucc).re ≤ (v 0).re :=
      fin_first_ge_last (fun k : Fin (m + 1) => (v k.castSucc).re) (fun k => hmono k.castSucc)
    have hpenult_ge_last : (v (Fin.last (m + 1))).re ≤ (v (Fin.last m).castSucc).re := by
      have h := hmono (Fin.last m)
      rwa [Fin.succ_last] at h
    have htri := semicircle_obtuse_normSq_le (hnorm 0) (hnorm (Fin.last m).castSucc) (hnorm (Fin.last (m + 1)))
      (him 0) (him (Fin.last m).castSucc) (him (Fin.last (m + 1))) h0_ge_penult hpenult_ge_last
    have hsucc_eq : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    have hcast0 : (Fin.castSucc (0 : Fin (m + 1))) = (0 : Fin (m + 2)) := rfl
    have hcomm_succ : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => Fin.succ_castSucc _
    simp_rw [hcomm_succ, hsucc_eq]
    rw [hcast0] at hind
    linarith

/-- **HJNS24 Lemma 3.5 (Zero-Trigonometry Stability Gap):** -/
theorem three_far_chord_sum_le {u₂ u₃ : ℂ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hu₂ : Complex.normSq u₂ = 1) (hu₃ : Complex.normSq u₃ = 1)
    (him₂ : 0 ≤ u₂.im) (him₃ : 0 ≤ u₃.im)
    (hre_ord : u₃.re ≤ u₂.re)
    (hfar₁₂ : |u₂.re| ≤ 1 - η) (hfar₁₃ : |u₃.re| ≤ 1 - η)
    (hfar₂₃ : cDot u₂ u₃ ≤ 1 - η) :
    Complex.normSq (1 - u₂) + Complex.normSq (u₂ - u₃) + Complex.normSq (u₃ - (-1)) ≤ 4 - η ^ 3 := by
  have hsum_id : Complex.normSq (1 - u₂) + Complex.normSq (u₂ - u₃) + Complex.normSq (u₃ - (-1)) =
      4 - 2 * (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) := by
    calc Complex.normSq (1 - u₂) + Complex.normSq (u₂ - u₃) + Complex.normSq (u₃ - (-1))
        = 2 * Complex.normSq u₂ + 2 * Complex.normSq u₃ - 2 * (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
      _ = 4 - 2 * (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) := by rw [hu₂, hu₃]; ring
  rw [hsum_id]
  simp only [Complex.normSq_apply] at hu₂ hu₃
  have hx2_hi : u₂.re ≤ 1 - η := (le_abs_self _).trans hfar₁₂
  have hx2_lo : -(1 - η) ≤ u₂.re := by linarith [neg_le_of_abs_le hfar₁₂]
  have hx3_hi : u₃.re ≤ 1 - η := (le_abs_self _).trans hfar₁₃
  have hx3_lo : -(1 - η) ≤ u₃.re := by linarith [neg_le_of_abs_le hfar₁₃]
  have h1x2 : η ≤ 1 - u₂.re := by linarith
  have h1x3 : η ≤ 1 + u₃.re := by linarith
  have him2_sq : (3 / 2) * η ≤ u₂.im ^ 2 := by nlinarith
  have him3_sq : (3 / 2) * η ≤ u₃.im ^ 2 := by nlinarith
  have him_prod : (3 / 2) * η ≤ u₂.im * u₃.im := by
    refine le_of_sq_le_sq_nonneg (by positivity) (mul_nonneg him₂ him₃) ?_
    calc ((3 / 2) * η) ^ 2 = ((3 / 2) * η) * ((3 / 2) * η) := sq _
      _ ≤ u₂.im ^ 2 * u₃.im ^ 2 := mul_le_mul him2_sq him3_sq (by positivity) (sq_nonneg _)
      _ = (u₂.im * u₃.im) ^ 2 := by ring
  have hsum_im_sq : 6 * η ≤ (u₂.im + u₃.im) ^ 2 := by nlinarith
  have hnorm_diff : 2 * η ≤ (u₂.re - u₃.re) ^ 2 + (u₂.im - u₃.im) ^ 2 := by
    dsimp [cDot] at hfar₂₃; nlinarith
  have him_diff_bound : 6 * η * (u₂.im - u₃.im) ^ 2 ≤ 4 * (u₂.re - u₃.re) ^ 2 := by
    have hid : (u₂.im + u₃.im) * (u₂.im - u₃.im) = u₃.re ^ 2 - u₂.re ^ 2 := by nlinarith
    have hsum_re : (u₃.re + u₂.re) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u₂.im, sq_nonneg u₃.im]
    calc 6 * η * (u₂.im - u₃.im) ^ 2
        ≤ (u₂.im + u₃.im) ^ 2 * (u₂.im - u₃.im) ^ 2 := mul_le_mul_of_nonneg_right hsum_im_sq (sq_nonneg _)
      _ = ((u₂.im + u₃.im) * (u₂.im - u₃.im)) ^ 2 := by ring
      _ = (u₃.re ^ 2 - u₂.re ^ 2) ^ 2 := by rw [hid]
      _ = (u₃.re + u₂.re) ^ 2 * (u₂.re - u₃.re) ^ 2 := by ring
      _ ≤ 4 * (u₂.re - u₃.re) ^ 2 := mul_le_mul_of_nonneg_right hsum_re (sq_nonneg _)
  have hdx_sq : η ^ 2 ≤ (u₂.re - u₃.re) ^ 2 := by nlinarith
  have hdx : η ≤ u₂.re - u₃.re := le_of_sq_le_sq_nonneg (le_of_lt hη0) (by linarith) hdx_sq
  have hmagic : (u₂.im * u₃.im) ^ 2 - ((1 - u₂.re) * (1 + u₃.re)) ^ 2 =
      2 * (1 - u₂.re) * (1 + u₃.re) * (u₂.re - u₃.re) := by
    have h2 : u₂.im ^ 2 = 1 - u₂.re * u₂.re := by linarith
    have h3 : u₃.im ^ 2 = 1 - u₃.re * u₃.re := by linarith
    calc (u₂.im * u₃.im) ^ 2 - ((1 - u₂.re) * (1 + u₃.re)) ^ 2
        = u₂.im ^ 2 * u₃.im ^ 2 - ((1 - u₂.re) * (1 + u₃.re)) ^ 2 := by ring
      _ = (1 - u₂.re * u₂.re) * (1 - u₃.re * u₃.re) - ((1 - u₂.re) * (1 + u₃.re)) ^ 2 := by rw [h2, h3]
      _ = 2 * (1 - u₂.re) * (1 + u₃.re) * (u₂.re - u₃.re) := by ring
  have hprod_nn : 0 ≤ (1 - u₂.re) * (1 + u₃.re) := mul_nonneg (by linarith) (by linarith)
  have hprod_le_im : (1 - u₂.re) * (1 + u₃.re) ≤ u₂.im * u₃.im :=
    le_of_sq_le_sq_nonneg hprod_nn (mul_nonneg him₂ him₃) (by
      have hrhs : 0 ≤ 2 * (1 - u₂.re) * (1 + u₃.re) * (u₂.re - u₃.re) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hη0, h1x2]))
          (by linarith only [hη0, h1x3])) (by linarith only [hη0, hdx])
      linarith only [hmagic, hrhs])
  have him2_le1 : u₂.im ≤ 1 := le_of_sq_le_sq_nonneg him₂ zero_le_one (by
    have := mul_self_nonneg u₂.re; linarith only [hu₂, this])
  have him3_le1 : u₃.im ≤ 1 := le_of_sq_le_sq_nonneg him₃ zero_le_one (by
    have := mul_self_nonneg u₃.re; linarith only [hu₃, this])
  have him_prod_le1 : u₂.im * u₃.im ≤ 1 := by
    calc u₂.im * u₃.im ≤ 1 * 1 := mul_le_mul him2_le1 him3_le1 him₃ zero_le_one
      _ = 1 := one_mul 1
  have hdenom_le2 : u₂.im * u₃.im + (1 - u₂.re) * (1 + u₃.re) ≤ 2 := by
    linarith only [him_prod_le1, hprod_le_im]
  have h12_ge : η ^ 2 ≤ (1 - u₂.re) * (1 + u₃.re) := by
    calc η ^ 2 = η * η := sq η
      _ ≤ (1 - u₂.re) * (1 + u₃.re) := mul_le_mul h1x2 h1x3 (le_of_lt hη0) (by linarith only [hη0, h1x2])
  have hnum_ge : 2 * η ^ 3 ≤ 2 * ((1 - u₂.re) * (1 + u₃.re)) * (u₂.re - u₃.re) := by
    calc 2 * η ^ 3 = 2 * η ^ 2 * η := by ring
      _ ≤ 2 * ((1 - u₂.re) * (1 + u₃.re)) * (u₂.re - u₃.re) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h12_ge (by norm_num)) hdx (le_of_lt hη0)
          (mul_nonneg (by norm_num) hprod_nn)
  have hdiff_nn : 0 ≤ u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re) := by linarith only [hprod_le_im]
  have hfact : (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) * (u₂.im * u₃.im + (1 - u₂.re) * (1 + u₃.re)) ≤
      (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) * 2 :=
    mul_le_mul_of_nonneg_left hdenom_le2 hdiff_nn
  have hfact_eq : (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) * (u₂.im * u₃.im + (1 - u₂.re) * (1 + u₃.re)) =
      (u₂.im * u₃.im) ^ 2 - ((1 - u₂.re) * (1 + u₃.re)) ^ 2 := by ring
  have h2num : 2 * ((1 - u₂.re) * (1 + u₃.re)) * (u₂.re - u₃.re) =
      2 * (1 - u₂.re) * (1 + u₃.re) * (u₂.re - u₃.re) := by ring
  have hη3 : 0 ≤ η ^ 3 := pow_nonneg (le_of_lt hη0) 3
  have hcomm2 : (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) * 2 =
      2 * (u₂.im * u₃.im - (1 - u₂.re) * (1 + u₃.re)) := by ring
  linarith only [hsum_id, hmagic, hnum_ge, hfact, hfact_eq, h2num, hη3, hcomm2]

/-- **Unified Orthogonal-Pair Absorption Theorem (HJNS24 Lemma 3.7 + Claim 3.11):** -/
theorem orthogonal_pair_sign_step {u v w : ℂ}
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hdot_le : cDot u v ≤ 0)
    (hregime : Complex.normSq w ≤ 1 ∨ (4 / 5 ≤ Complex.normSq (u + v) ∧ Complex.normSq w ≤ 3)) :
    ∃ s₁ s₂ : Bool, Complex.normSq (w + bSign s₁ * u + bSign s₂ * v) ≤ 2 := by
  let p := u + v
  let q := u - v
  let P := Complex.normSq p
  let Q := Complex.normSq q
  let K2 := Complex.normSq w
  have hP_eq : P = 2 + 2 * cDot u v := by dsimp [P, p]; rw [normSq_add_eq_cDot, hu, hv]; ring
  have hQ_eq : Q = 4 - P := by dsimp [Q, q]; rw [normSq_sub_eq_cDot, hu, hv, hP_eq]; ring
  have hP_le : P ≤ 2 := by linarith
  have hP_nonneg : 0 ≤ P := Complex.normSq_nonneg p
  have hQ_ge : 2 ≤ Q := by linarith
  have hK2_nonneg : 0 ≤ K2 := Complex.normSq_nonneg w
  have hp_pos : bSign true * u + bSign true * v = p := by simp [bSign, p]
  have hp_neg : bSign false * u + bSign false * v = -p := by simp [bSign, p]; ring
  have hq_pos : bSign true * u + bSign false * v = q := by simp [bSign, q]; ring
  have hq_neg : bSign false * u + bSign true * v = -q := by simp [bSign, q]; ring
  have hex_p : ∃ s₁ s₂ : Bool, Complex.normSq (w + bSign s₁ * u + bSign s₂ * v) =
      K2 + P - 2 * |cDot w p| := by
    by_cases hwp : 0 ≤ cDot w p
    · refine ⟨false, false, ?_⟩
      rw [add_assoc, hp_neg, ← sub_eq_add_neg, normSq_sub_eq_cDot, abs_of_nonneg hwp]
    · have hwp' : cDot w p < 0 := lt_of_not_ge hwp
      refine ⟨true, true, ?_⟩
      rw [add_assoc, hp_pos, normSq_add_eq_cDot, abs_of_neg hwp']; ring
  have hex_q : ∃ s₁ s₂ : Bool, Complex.normSq (w + bSign s₁ * u + bSign s₂ * v) =
      K2 + Q - 2 * |cDot w q| := by
    by_cases hwq : 0 ≤ cDot w q
    · refine ⟨false, true, ?_⟩
      rw [add_assoc, hq_neg, ← sub_eq_add_neg, normSq_sub_eq_cDot, abs_of_nonneg hwq]
    · have hwq' : cDot w q < 0 := lt_of_not_ge hwq
      refine ⟨true, false, ?_⟩
      rw [add_assoc, hq_pos, normSq_add_eq_cDot, abs_of_neg hwq']; ring
  obtain ⟨sp1, sp2, hEp⟩ := hex_p
  obtain ⟨sq1, sq2, hEq⟩ := hex_q
  by_cases hP_zero : P = 0
  · refine ⟨sp1, sp2, ?_⟩
    rw [hEp]
    rcases hregime with hK1 | ⟨hP45, _⟩
    · linarith [abs_nonneg (cDot w p)]
    · linarith
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP_zero)
    have hQ_pos : 0 < Q := by linarith
    have hpq_orth : cDot p q = 0 := by
      calc cDot p q = (u.re * u.re + u.im * u.im) - (v.re * v.re + v.im * v.im) := by
            dsimp [p, q, cDot]; ring
        _ = Complex.normSq u - Complex.normSq v := by simp [Complex.normSq_apply]
        _ = 0 := by rw [hu, hv, sub_self]
    have hpyth : Q * |cDot w p| ^ 2 + P * |cDot w q| ^ 2 = P * Q * K2 := by
      rw [sq_abs, sq_abs]
      have hid2d : Q * (cDot w p) ^ 2 + P * (cDot w q) ^ 2 =
          P * Q * K2 + cDot p q * (2 * cDot w p * cDot w q - cDot p q * K2) := by
        dsimp [P, Q, K2, cDot]; simp only [Complex.normSq_apply]; ring
      rw [hid2d, hpq_orth, zero_mul, add_zero]
    by_contra! hboth_gt
    have hgt_p : 2 < K2 + P - 2 * |cDot w p| := by linarith [hboth_gt sp1 sp2]
    have hgt_q : 2 < K2 + Q - 2 * |cDot w q| := by linarith [hboth_gt sq1 sq2]
    have hap : 2 * |cDot w p| < K2 + P - 2 := by linarith
    have haq : 2 * |cDot w q| < K2 + Q - 2 := by linarith
    have hKp_pos : 0 ≤ |cDot w p| := abs_nonneg _
    have hKq_pos : 0 ≤ |cDot w q| := abs_nonneg _
    have hsq_p : 4 * |cDot w p| ^ 2 < (K2 + P - 2) ^ 2 := by nlinarith
    have hsq_q : 4 * |cDot w q| ^ 2 < (K2 + Q - 2) ^ 2 := by nlinarith
    have hcomb : 4 * P * Q * K2 < Q * (K2 + P - 2) ^ 2 + P * (K2 + Q - 2) ^ 2 := by
      have h1 : Q * (4 * |cDot w p| ^ 2) < Q * (K2 + P - 2) ^ 2 := mul_lt_mul_of_pos_left hsq_p hQ_pos
      have h2 : P * (4 * |cDot w q| ^ 2) < P * (K2 + Q - 2) ^ 2 := mul_lt_mul_of_pos_left hsq_q hP_pos
      linarith [hpyth]
    have hmagic_id : 4 * P * Q * K2 - (Q * (K2 + P - 2) ^ 2 + P * (K2 + Q - 2) ^ 2) =
        4 * (4 - (K2 - 2) ^ 2 - (P - 2) ^ 2) := by
      rw [hQ_eq]; ring
    have hneg_rhs : 4 - (K2 - 2) ^ 2 - (P - 2) ^ 2 < 0 := by linarith
    rcases hregime with hK1 | ⟨hP45, hK3⟩
    · have hu_pos : 0 < 2 - K2 := by linarith
      have hv_nonneg : 0 ≤ 2 - P := by linarith
      have huv_lt : (2 - K2) + (2 - P) < 2 := by linarith
      nlinarith
    · by_cases hK_lt1 : K2 ≤ 1
      · have hu_pos : 0 < 2 - K2 := by linarith
        have hv_nonneg : 0 ≤ 2 - P := by linarith
        have huv_lt : (2 - K2) + (2 - P) < 2 := by linarith
        nlinarith
      · have hK_gt1 : 1 < K2 := lt_of_not_ge hK_lt1
        have hK_sq : (K2 - 2) ^ 2 ≤ 1 := by nlinarith
        have hP_sq : (P - 2) ^ 2 ≤ 36 / 25 := by nlinarith
        linarith

/-- **HJNS24 Lemma 3.7 (Strengthened to `normSq w ≤ 1`):** -/
theorem two_step_absorb_ball_one {u v w : ℂ}
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) (hw : Complex.normSq w ≤ 1) :
    ∃ s₁ s₂ : Bool, Complex.normSq (w + bSign s₁ * u + bSign s₂ * v) ≤ 2 := by
  by_cases hdot : cDot u v ≤ 0
  · exact orthogonal_pair_sign_step hu hv hdot (Or.inl hw)
  · have hdot_gt : 0 < cDot u v := lt_of_not_ge hdot
    have hv' : Complex.normSq (-v) = 1 := by simpa using hv
    have hdot' : cDot u (-v) ≤ 0 := by dsimp [cDot] at hdot_gt ⊢; linarith
    obtain ⟨s₁, s₂, hs⟩ := orthogonal_pair_sign_step hu hv' hdot' (Or.inl hw)
    refine ⟨s₁, !s₂, ?_⟩
    have hneg_sign : bSign (!s₂) * v = bSign s₂ * (-v) := by cases s₂ <;> simp [bSign]
    rwa [hneg_sign]

/-- **HJNS24 Proposition 3.10(b) / Claim 3.11 (Three-Step Absorption at Rational `3/5`):** -/
theorem three_step_absorb_ball_sqrt2 {u v z₃ w : ℂ}
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) (hz₃ : Complex.normSq z₃ = 1)
    (hfar : |cDot u v| ≤ 3 / 5) (hw : Complex.normSq w ≤ 2) :
    ∃ s₁ s₂ s₃ : Bool, Complex.normSq (w + bSign s₁ * u + bSign s₂ * v + bSign s₃ * z₃) ≤ 2 := by
  obtain ⟨s₃, hs₃⟩ : ∃ s₃ : Bool, Complex.normSq (w + bSign s₃ * z₃) ≤ 3 := by
    by_cases hwz : 0 ≤ cDot w z₃
    · refine ⟨false, ?_⟩
      simp only [bSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
      rw [normSq_sub_eq_cDot, hz₃]; linarith
    · have hwz' : cDot w z₃ < 0 := lt_of_not_ge hwz
      refine ⟨true, ?_⟩
      simp only [bSign, ↓reduceIte, one_mul]
      rw [normSq_add_eq_cDot, hz₃]; linarith
  let w' := w + bSign s₃ * z₃
  by_cases hdot : cDot u v ≤ 0
  · have hlo : -(3 / 5) ≤ cDot u v := by linarith [neg_le_of_abs_le hfar]
    have hP45 : 4 / 5 ≤ Complex.normSq (u + v) := by rw [normSq_add_eq_cDot, hu, hv]; linarith
    obtain ⟨s₁, s₂, h12⟩ := orthogonal_pair_sign_step hu hv hdot (Or.inr ⟨hP45, hs₃⟩)
    refine ⟨s₁, s₂, s₃, ?_⟩
    have heq : w + bSign s₁ * u + bSign s₂ * v + bSign s₃ * z₃ =
        w' + bSign s₁ * u + bSign s₂ * v := by dsimp [w']; ring
    rwa [heq]
  · have hdot_gt : 0 < cDot u v := lt_of_not_ge hdot
    have hhi : cDot u v ≤ 3 / 5 := (le_abs_self _).trans hfar
    have hv' : Complex.normSq (-v) = 1 := by simpa using hv
    have hdot' : cDot u (-v) ≤ 0 := by dsimp [cDot] at hdot_gt ⊢; linarith
    have hP45 : 4 / 5 ≤ Complex.normSq (u + (-v)) := by
      rw [normSq_add_eq_cDot, hu, hv']
      have : cDot u (-v) = -cDot u v := by dsimp [cDot]; ring
      linarith
    obtain ⟨s₁, s₂, h12⟩ := orthogonal_pair_sign_step hu hv' hdot' (Or.inr ⟨hP45, hs₃⟩)
    refine ⟨s₁, !s₂, s₃, ?_⟩
    have hneg_sign : bSign (!s₂) * v = bSign s₂ * (-v) := by cases s₂ <;> simp [bSign]
    have heq : w + bSign s₁ * u + bSign (!s₂) * v + bSign s₃ * z₃ =
        w' + bSign s₁ * u + bSign s₂ * (-v) := by rw [hneg_sign]; dsimp [w']; ring
    rwa [heq]

/-- **HJNS24 Claim 3.12 (Pythagorean `3/5` Dichotomy, Zero-Trigonometry Proof):** -/
theorem short_arc_or_far_pair {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ k, Complex.normSq (z k) = 1) :
    (∃ i j, |cDot (z i) (z j)| ≤ 3 / 5) ∨
    (∃ i, ∀ j, ∃ s : Bool, 0 ≤ cDet (z i) (bSign s * z j) ∧ 3 / 5 ≤ cDot (z i) (bSign s * z j)) := by
  classical
  by_cases hfar : ∃ i j, |cDot (z i) (z j)| ≤ 3 / 5
  · exact Or.inl hfar
  · have hclose : ∀ i j, 3 / 5 < |cDot (z i) (z j)| := by
      intro i j; by_contra hle; exact hfar ⟨i, j, not_lt.mp hle⟩
    right
    let idx0 : Fin n := ⟨0, hn⟩
    let s0 : Fin n → Bool := fun k => decide (0 ≤ cDot (z idx0) (z k))
    let u : Fin n → ℂ := fun k => bSign (s0 k) * z k
    have hu_norm : ∀ k, Complex.normSq (u k) = 1 := fun k => by
      dsimp [u]; cases s0 k <;> simp [bSign, hz k]
    have hu_dot0 : ∀ k, 3 / 5 < cDot (z idx0) (u k) := by
      intro k
      have hk := hclose idx0 k
      dsimp [u, s0]
      by_cases hpos : 0 ≤ cDot (z idx0) (z k)
      · simp only [hpos, decide_true, bSign, ↓reduceIte, one_mul]
        rwa [abs_of_nonneg hpos] at hk
      · simp only [hpos, decide_false, bSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have hneg0 : cDot (z idx0) (z k) < 0 := lt_of_not_ge hpos
        have hneg : cDot (z idx0) (-z k) = -cDot (z idx0) (z k) := by dsimp [cDot]; ring
        rw [abs_of_neg hneg0] at hk
        linarith
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨idx0, Finset.mem_univ _⟩
    obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun k => cDet (z idx0) (u k)) hne
    refine ⟨i, fun j => ?_⟩
    let s : Bool := (s0 i == s0 j)
    let xi := cDot (z idx0) (u i)
    let yi := cDet (z idx0) (u i)
    let xj := cDot (z idx0) (u j)
    let yj := cDet (z idx0) (u j)
    have hy_le : yi ≤ yj := hi_min j (Finset.mem_univ j)
    have hxi : 3 / 5 < xi := hu_dot0 i
    have hxj : 3 / 5 < xj := hu_dot0 j
    have hxi_sq : xi ^ 2 + yi ^ 2 = 1 := brahmagupta_unit (hz idx0) (hu_norm i)
    have hxj_sq : xj ^ 2 + yj ^ 2 = 1 := brahmagupta_unit (hz idx0) (hu_norm j)
    refine ⟨s, ?_, ?_⟩
    · have hscale : cDet (z i) (bSign s * z j) = cDet (u i) (u j) := by
        dsimp [u, s, cDet]; cases s0 i <;> cases s0 j <;> simp [bSign]
      rw [hscale]
      have hdet_rot : cDet (u i) (u j) = xi * yj - yi * xj := by
        have hf := cDet_frame_unit (hz idx0) (u := u i) (w := u j)
        have hd1 : cDot (u i) (z idx0) = xi := by dsimp [xi, cDot]; ring
        have hd2 : cDot (u j) (z idx0) = xj := by dsimp [xj, cDot]; ring
        have ht1 : cDet (z idx0) (u j) = yj := rfl
        have ht2 : cDet (u i) (z idx0) = -yi := by dsimp [yi, cDet]; ring
        rw [hd1, hd2, ht1, ht2] at hf
        linarith
      rw [hdet_rot]
      by_cases hy2 : 0 ≤ yi
      · have hyj_pos : 0 ≤ yj := le_trans hy2 hy_le
        have hx_sq : xj ^ 2 ≤ xi ^ 2 := by nlinarith
        have hx_le : xj ≤ xi := le_of_sq_le_sq_nonneg (by linarith) (by linarith) hx_sq
        nlinarith
      · have hyi_neg : yi < 0 := lt_of_not_ge hy2
        by_cases hyj_pos : 0 ≤ yj
        · nlinarith
        · have hyj_neg : yj < 0 := lt_of_not_ge hyj_pos
          have hx_sq : xi ^ 2 ≤ xj ^ 2 := by nlinarith
          have hx_le : xi ≤ xj := le_of_sq_le_sq_nonneg (by linarith) (by linarith) hx_sq
          nlinarith
    · have hscale : cDot (z i) (bSign s * z j) = cDot (u i) (u j) := by
        dsimp [u, s, cDot]; cases s0 i <;> cases s0 j <;> simp [bSign]
      rw [hscale]
      have hdot_rot : cDot (u i) (u j) = xi * xj + yi * yj := by
        have hf := cDot_frame_unit (hz idx0) (u := u i) (w := u j)
        have hd1 : cDot (u i) (z idx0) = xi := by dsimp [xi, cDot]; ring
        have hd2 : cDot (u j) (z idx0) = xj := by dsimp [xj, cDot]; ring
        have ht1 : cDet (z idx0) (u j) = yj := rfl
        have ht2 : cDet (u i) (z idx0) = -yi := by dsimp [yi, cDet]; ring
        rw [hd1, hd2, ht1, ht2] at hf
        linarith
      have habs_gt : 3 / 5 < |cDot (u i) (u j)| := by
        have hraw := hclose i j
        have heq_abs : |cDot (u i) (u j)| = |cDot (z i) (z j)| := by
          have hpm : cDot (u i) (u j) = cDot (z i) (z j) ∨ cDot (u i) (u j) = -cDot (z i) (z j) := by
            dsimp [u, cDot]; cases s0 i <;> cases s0 j <;> [left; right; right; left] <;> simp [bSign] <;> ring
          rcases hpm with h1 | h1 <;> simp [h1]
        rwa [heq_abs]
      have hyi_sq : yi ^ 2 < 16 / 25 := by nlinarith
      have hyj_sq : yj ^ 2 < 16 / 25 := by nlinarith
      have hy_prod : -(16 / 25) < yi * yj := by nlinarith [sq_nonneg (yi + yj)]
      have hnot_neg : -(3 / 5) < cDot (u i) (u j) := by
        rw [hdot_rot]; nlinarith
      rcases le_or_gt 0 (cDot (u i) (u j)) with hpos | hneg
      · rw [abs_of_nonneg hpos] at habs_gt; exact le_of_lt habs_gt
      · rw [abs_of_neg hneg] at habs_gt; linarith


end Erdos395
