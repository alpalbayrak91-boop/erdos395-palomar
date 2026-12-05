/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395.Defs
public import Erdos395.ZeroTrigCore
public import Erdos395.PairingEngine
public import Erdos395.PairingProb
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace Erdos395

open scoped BigOperators
open Classical

/-! ### 4. Cluster Pairing Bound (`(2, 1/20)`-Close Helper) -/

lemma single_cluster_even_pairs {t : ℕ} (z : Fin (2 * t) → ℂ) (x₀ : ℂ)
    (hx₀ : Complex.normSq x₀ = 1)
    (hz : ∀ k, Complex.normSq (z k) = 1)
    (hclose : ∀ k, 19 / 20 ≤ |cDot (z k) x₀|) :
    ∃ (σ : Fin (2 * t) ≃ Fin (2 * t)) (s : Fin (2 * t) → Bool) (u v : Fin t → ℂ),
      (∀ j, Complex.normSq (u j) = 1) ∧ (∀ j, Complex.normSq (v j) = 1) ∧
      pairVec u v = (fun x => bSign (s x) * z (σ x)) ∧
      (∑ j : Fin t, Complex.normSq (u j - v j)) ≤ 2 / 5 := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨Equiv.refl _, fun _ => true, Fin.elim0, Fin.elim0,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, by norm_num⟩
    ext x; exact Fin.elim0 x
  · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht
    let s₀ : Fin (2 * t) → Bool := fun k => decide (0 ≤ cDot (z k) x₀)
    let z₁ : Fin (2 * t) → ℂ := fun k => bSign (s₀ k) * z k
    have hz₁_norm : ∀ k, Complex.normSq (z₁ k) = 1 := fun k => by
      dsimp [z₁]; cases s₀ k <;> simp [bSign, hz k]
    have hz₁_dot : ∀ k, 19 / 20 ≤ cDot (z₁ k) x₀ := by
      intro k
      have hk := hclose k
      dsimp [z₁, s₀]
      by_cases hpos : 0 ≤ cDot (z k) x₀
      · simp only [hpos, decide_true, bSign, ↓reduceIte, one_mul]
        rwa [abs_of_nonneg hpos] at hk
      · simp only [hpos, decide_false, bSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have hneg : cDot (z k) x₀ < 0 := lt_of_not_ge hpos
        rw [abs_of_neg hneg] at hk
        have : cDot (-z k) x₀ = -cDot (z k) x₀ := by dsimp [cDot]; ring
        linarith
    let rot : ℂ → ℂ := fun w => Complex.I * (star x₀ * w)
    have hrot_norm : ∀ w, Complex.normSq w = 1 → Complex.normSq (rot w) = 1 := fun w hw => by
      simp [rot, Complex.normSq_mul, hx₀, hw]
    have hrot_im : ∀ w, (rot w).im = cDot w x₀ := fun w => by
      simp [rot, cDot]; ring
    have hrot_diff : ∀ w₁ w₂, Complex.normSq (rot w₁ - rot w₂) = Complex.normSq (w₁ - w₂) := by
      intro w₁ w₂
      have : rot w₁ - rot w₂ = Complex.I * (star x₀ * (w₁ - w₂)) := by dsimp [rot]; ring
      rw [this, Complex.normSq_mul, Complex.normSq_mul]
      simp [hx₀]
    let π : Equiv.Perm (Fin (2 * t)) := Tuple.sort (fun k : Fin (2 * t) => -(rot (z₁ k)).re)
    have hmono := Tuple.monotone_sort (fun k : Fin (2 * t) => -(rot (z₁ k)).re)
    let z₂ : Fin (2 * t) → ℂ := fun k => z₁ (π k)
    let u : Fin t → ℂ := fun j => z₂ ⟨2 * j.val, by omega⟩
    let v : Fin t → ℂ := fun j => z₂ ⟨2 * j.val + 1, by omega⟩
    refine ⟨(stdPairPerm t).trans π, fun x => s₀ (π (stdPairPerm t x)), u, v,
      fun j => hz₁_norm _, fun j => hz₁_norm _, ?_, ?_⟩
    · have hp := pairVec_eq_stdPairPerm z₂
      ext x
      rw [hp]
      simp [z₂, z₁, bSign]
    · let f : ℕ → ℂ := fun k => if hk : k < 2 * t then rot (z₂ ⟨k, hk⟩) else 1
      have hpair_le : (∑ j : Fin t, Complex.normSq (u j - v j)) ≤
          ∑ k ∈ Finset.Ico 0 (2 * t - 1), Complex.normSq (f k - f (k + 1)) := by
        have hcongr : (∑ j : Fin t, Complex.normSq (u j - v j)) =
            ∑ j : Fin t, (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1))) j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h0 : 2 * j.val < 2 * t := by omega
          have h1 : 2 * j.val + 1 < 2 * t := by omega
          simp only [u, v, f, h0, h1, ↓reduceDIte]
          exact (hrot_diff _ _).symm
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1)))]
        let emb : ℕ ↪ ℕ := ⟨fun j => 2 * j, fun a b h => by dsimp at h; omega⟩
        have himg : Finset.map emb (Finset.range t) ⊆ Finset.Ico 0 (2 * t - 1) := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
          have hj' := Finset.mem_range.mp hj
          rw [Finset.mem_Ico]; change 0 ≤ 2 * j ∧ 2 * j < 2 * t - 1; omega
        calc (∑ j ∈ Finset.range t, Complex.normSq (f (2 * j) - f (2 * j + 1)))
            = ∑ x ∈ Finset.map emb (Finset.range t), Complex.normSq (f x - f (x + 1)) := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ k ∈ Finset.Ico 0 (2 * t - 1), Complex.normSq (f k - f (k + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Complex.normSq_nonneg _
      have hchain := nat_chain_normSq_le f (a := 0) (b := 2 * t - 1) (by omega)
        (fun k _ hk => by
          have hk' : k < 2 * t := by omega
          simp only [f, hk', ↓reduceDIte]
          exact hrot_norm _ (hz₁_norm _))
        (fun k _ hk => by
          have hk' : k < 2 * t := by omega
          simp only [f, hk', ↓reduceDIte, hrot_im]
          exact le_trans (by norm_num) (hz₁_dot _))
        (fun k _ hk => by
          have hk0 : k < 2 * t := by omega
          have hk1 : k + 1 < 2 * t := by omega
          simp only [f, hk0, hk1, ↓reduceDIte]
          have hle : (⟨k, hk0⟩ : Fin (2 * t)) ≤ ⟨k + 1, hk1⟩ := by simp [Fin.le_iff_val_le_val]
          have hm := hmono hle
          simp only [Function.comp_apply, z₂] at hm ⊢
          linarith)
      have hend_le : Complex.normSq (f 0 - f (2 * t - 1)) ≤ 2 / 5 := by
        have h0 : 0 < 2 * t := by omega
        have h1 : 2 * t - 1 < 2 * t := by omega
        simp only [f, h0, h1, ↓reduceDIte]
        let ua := rot (z₂ ⟨0, h0⟩)
        let ub := rot (z₂ ⟨2 * t - 1, h1⟩)
        have hua_norm : Complex.normSq ua = 1 := hrot_norm _ (hz₁_norm _)
        have hub_norm : Complex.normSq ub = 1 := hrot_norm _ (hz₁_norm _)
        have hua_im : 19 / 20 ≤ ua.im := by dsimp [ua]; rw [hrot_im]; exact hz₁_dot _
        have hub_im : 19 / 20 ≤ ub.im := by dsimp [ub]; rw [hrot_im]; exact hz₁_dot _
        have hua_sq : ua.re ^ 2 + ua.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hua_norm
        have hub_sq : ub.re ^ 2 + ub.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hub_norm
        have hua_re_sq : ua.re ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by nlinarith
        have hub_re_sq : ub.re ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by nlinarith
        have hua_lo : -(5 / 16 : ℝ) ≤ ua.re := by
          by_contra hc; nlinarith
        have hua_hi : ua.re ≤ 5 / 16 := by
          by_contra hc; nlinarith
        have hub_lo : -(5 / 16 : ℝ) ≤ ub.re := by
          by_contra hc; nlinarith
        have hub_hi : ub.re ≤ 5 / 16 := by
          by_contra hc; nlinarith
        have hre_prod : -(25 / 256 : ℝ) ≤ ua.re * ub.re := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hua_hi) (show 0 ≤ ub.re + 5 / 16 by linarith),
                     mul_nonneg (show 0 ≤ ua.re + 5 / 16 by linarith) (sub_nonneg.mpr hub_hi)]
        have him_prod : (361 / 400 : ℝ) ≤ ua.im * ub.im := by nlinarith
        change Complex.normSq (ua - ub) ≤ 2 / 5
        rw [normSq_sub_eq_cDot, hua_norm, hub_norm]
        dsimp [cDot]
        linarith
      exact hpair_le.trans (hchain.trans hend_le)

/-- Combining two even-sized `(1/20)`-clusters of sizes `2*t₁` and `2*t₂` (`t₁ + t₂ = m ≥ 1`). -/
lemma two_clusters_even_bound {t₁ t₂ n : ℕ} (hm : 1 ≤ t₁ + t₂)
    (hn : 2 * t₁ + 2 * t₂ = n)
    (σ_part : Sum (Fin (2 * t₁)) (Fin (2 * t₂)) ≃ Fin n)
    (z : Fin n → ℂ) (x₁ x₂ : ℂ)
    (hx₁ : Complex.normSq x₁ = 1) (hx₂ : Complex.normSq x₂ = 1)
    (hz : ∀ k, Complex.normSq (z k) = 1)
    (hc₁ : ∀ i : Fin (2 * t₁), 19 / 20 ≤ |cDot (z (σ_part (Sum.inl i))) x₁|)
    (hc₂ : ∀ j : Fin (2 * t₂), 19 / 20 ≤ |cDot (z (σ_part (Sum.inr j))) x₂|) :
    cBallOne * (2 : ℝ) ^ n ≤ ((t₁ + t₂ : ℕ) : ℝ) * ((boolGood z 1).card : ℝ) := by
  obtain ⟨σ₁, s₁, u₁, v₁, hu₁, hv₁, hp₁, hd₁⟩ :=
    single_cluster_even_pairs (fun i => z (σ_part (Sum.inl i))) x₁ hx₁ (fun i => hz _) hc₁
  obtain ⟨σ₂, s₂, u₂, v₂, hu₂, hv₂, hp₂, hd₂⟩ :=
    single_cluster_even_pairs (fun j => z (σ_part (Sum.inr j))) x₂ hx₂ (fun j => hz _) hc₂
  let m := t₁ + t₂
  let eqM : Sum (Fin t₁) (Fin t₂) ≃ Fin m := finSumFinEquiv
  let u : Fin m → ℂ := fun k => match eqM.symm k with | Sum.inl a => u₁ a | Sum.inr b => u₂ b
  let v : Fin m → ℂ := fun k => match eqM.symm k with | Sum.inl a => v₁ a | Sum.inr b => v₂ b
  have hu_n : ∀ k, Complex.normSq (u k) = 1 := fun k => by
    dsimp [u]; rcases eqM.symm k with a | b; exact hu₁ a; exact hu₂ b
  have hv_n : ∀ k, Complex.normSq (v k) = 1 := fun k => by
    dsimp [v]; rcases eqM.symm k with a | b; exact hv₁ a; exact hv₂ b
  have hdiff : (∑ k : Fin m, Complex.normSq (u k - v k)) ≤ 4 / 5 := by
    rw [← Equiv.sum_comp eqM, Fintype.sum_sum_type]
    have h1 : (∑ a : Fin t₁, Complex.normSq (u (eqM (Sum.inl a)) - v (eqM (Sum.inl a)))) =
        ∑ a : Fin t₁, Complex.normSq (u₁ a - v₁ a) := by
      refine Finset.sum_congr rfl fun a _ => by simp [u, v, eqM]
    have h2 : (∑ b : Fin t₂, Complex.normSq (u (eqM (Sum.inr b)) - v (eqM (Sum.inr b)))) =
        ∑ b : Fin t₂, Complex.normSq (u₂ b - v₂ b) := by
      refine Finset.sum_congr rfl fun b _ => by simp [u, v, eqM]
    rw [h1, h2]; linarith
  have hbound := paired_bound_ball_one hm u v hu_n hv_n hdiff
  let eqP1 := pairSumEquiv t₁
  let eqP2 := pairSumEquiv t₂
  let eqPM := pairSumEquiv m
  let shuffle : Sum (Fin m) (Fin m) ≃ Sum (Sum (Fin t₁) (Fin t₁)) (Sum (Fin t₂) (Fin t₂)) :=
    { toFun := fun x => match x with
        | Sum.inl k => match eqM.symm k with
          | Sum.inl a => Sum.inl (Sum.inl a)
          | Sum.inr b => Sum.inr (Sum.inl b)
        | Sum.inr k => match eqM.symm k with
          | Sum.inl a => Sum.inl (Sum.inr a)
          | Sum.inr b => Sum.inr (Sum.inr b)
      invFun := fun y => match y with
        | Sum.inl (Sum.inl a) => Sum.inl (eqM (Sum.inl a))
        | Sum.inl (Sum.inr a) => Sum.inr (eqM (Sum.inl a))
        | Sum.inr (Sum.inl b) => Sum.inl (eqM (Sum.inr b))
        | Sum.inr (Sum.inr b) => Sum.inr (eqM (Sum.inr b))
      left_inv := fun x => by
        rcases x with k | k <;> {
          rcases h : eqM.symm k with a | b
          · have hk : eqM (Sum.inl a) = k := (eqM.eq_symm_apply).mp h.symm
            simp [h, hk]
          · have hk : eqM (Sum.inr b) = k := (eqM.eq_symm_apply).mp h.symm
            simp [h, hk] }
      right_inv := fun y => by
        rcases y with (a | a) | (b | b) <;> simp [eqM] }
  let totalEquiv : Fin (2 * m) ≃ Fin n :=
    eqPM.symm.trans (shuffle.trans ((eqP1.sumCongr eqP2).trans
      ((σ₁.sumCongr σ₂).trans σ_part)))
  let totalSign : Fin (2 * m) → Bool := fun x =>
    match shuffle (eqPM.symm x) with
    | Sum.inl y₁ => s₁ (eqP1 y₁)
    | Sum.inr y₂ => s₂ (eqP2 y₂)
  have hpv_eq : pairVec u v = fun x => bSign (totalSign x) * z (totalEquiv x) := by
    ext x
    simp only [pairVec, totalSign, totalEquiv, Equiv.trans_apply]
    change (match eqPM.symm x with | Sum.inl k => u k | Sum.inr k => v k) = _
    rcases hpm : eqPM.symm x with k | k
    · rcases hm_k : eqM.symm k with a | b
      · have hp1x := congr_fun hp₁ (eqP1 (Sum.inl a))
        simp only [pairVec, eqP1, Equiv.symm_apply_apply] at hp1x
        simpa [u, shuffle, hpm, hm_k, eqP1] using hp1x
      · have hp2x := congr_fun hp₂ (eqP2 (Sum.inl b))
        simp only [pairVec, eqP2, Equiv.symm_apply_apply] at hp2x
        simpa [u, shuffle, hpm, hm_k, eqP2] using hp2x
    · rcases hm_k : eqM.symm k with a | b
      · have hp1x := congr_fun hp₁ (eqP1 (Sum.inr a))
        simp only [pairVec, eqP1, Equiv.symm_apply_apply] at hp1x
        simpa [v, shuffle, hpm, hm_k, eqP1] using hp1x
      · have hp2x := congr_fun hp₂ (eqP2 (Sum.inr b))
        simp only [pairVec, eqP2, Equiv.symm_apply_apply] at hp2x
        simpa [v, shuffle, hpm, hm_k, eqP2] using hp2x
  rw [hpv_eq, boolGood_card_perm_sign] at hbound
  have hn_eq : 2 * m = n := by dsimp [m]; omega
  rwa [hn_eq] at hbound

/-! ### 5. Even Theorem (HJNS24 Theorem 3.8) -/

noncomputable def cEven : ℝ := min cBallSqrt2 (min (cBallOne / 4) (1 / 4))

lemma cEven_pos : 0 < cEven := by
  unfold cEven
  refine lt_min cBallSqrt2_pos (lt_min ?_ (by norm_num))
  linarith [cBallOne_pos]

theorem even_erdos_395 {m : ℕ} (hm : 1 ≤ m) (z : Fin (2 * m) → ℂ)
    (hz : ∀ i, Complex.normSq (z i) = 1) :
    cEven * (2 : ℝ) ^ (2 * m) ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) := by
  by_cases hclose : ∃ i₁ i₂ : Fin (2 * m), ∀ k : Fin (2 * m),
      19 / 20 ≤ |cDot (z k) (z i₁)| ∨ 19 / 20 ≤ |cDot (z k) (z i₂)|
  · -- Case B: `(2, 1/20)`-close
    obtain ⟨i₁, i₂, hcov⟩ := hclose
    let A : Finset (Fin (2 * m)) := Finset.univ.filter (fun k => 19 / 20 ≤ |cDot (z k) (z i₁)|)
    let B : Finset (Fin (2 * m)) := Aᶜ
    have hB_close : ∀ k ∈ B, 19 / 20 ≤ |cDot (z k) (z i₂)| := by
      intro k hk
      have hkA : k ∉ A := Finset.mem_compl.mp hk
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
      rcases hcov k with h1 | h2
      · exact absurd h1 hkA
      · exact h2
    have hAB_card : A.card + B.card = 2 * m := by
      have := Finset.card_add_card_compl A
      simpa [B] using this
    let eqAB : Sum (Fin A.card) (Fin B.card) ≃ Fin (2 * m) :=
      (A.equivFin.symm.sumCongr B.equivFin.symm).trans
        (((Equiv.subtypeEquivRight fun _ => Finset.mem_coe.symm).sumCongr
          (Equiv.subtypeEquivRight fun x => by simp [B])).trans
          (Equiv.Set.sumCompl (A : Set (Fin (2 * m)))))
    have heqAB_l : ∀ x, eqAB (Sum.inl x) = (A.equivFin.symm x).1 := fun _ => rfl
    have heqAB_r : ∀ y, eqAB (Sum.inr y) = (B.equivFin.symm y).1 := fun _ => rfl
    by_cases hevenA : Even A.card
    · obtain ⟨t₁, ht₁⟩ := hevenA
      have ht₁' : A.card = 2 * t₁ := by omega
      have ht₂_even : Even B.card := by
        refine ⟨m - t₁, ?_⟩; omega
      obtain ⟨t₂, ht₂⟩ := ht₂_even
      have ht₂' : B.card = 2 * t₂ := by omega
      have hsum_t : t₁ + t₂ = m := by omega
      let σ_part : Sum (Fin (2 * t₁)) (Fin (2 * t₂)) ≃ Fin (2 * m) :=
        ((finCongr ht₁'.symm).sumCongr (finCongr ht₂'.symm)).trans eqAB
      have hcl := two_clusters_even_bound (by omega : 1 ≤ t₁ + t₂) (by omega)
        σ_part z (z i₁) (z i₂) (hz i₁) (hz i₂) hz
        (fun a => by
          have hmem := (A.equivFin.symm (finCongr ht₁'.symm a)).2
          have hEq : σ_part (Sum.inl a) = (A.equivFin.symm (finCongr ht₁'.symm a)).1 := rfl
          rw [hEq]
          exact (Finset.mem_filter.mp hmem).2)
        (fun b => by
          have hmem := (B.equivFin.symm (finCongr ht₂'.symm b)).2
          have hEq : σ_part (Sum.inr b) = (B.equivFin.symm (finCongr ht₂'.symm b)).1 := rfl
          rw [hEq]
          exact hB_close _ hmem)
      have hmono := boolGood_mono z (r₁ := 1) (r₂ := √2) (by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      have hcard_R : ((boolGood z 1).card : ℝ) ≤ ((boolGood z √2).card : ℝ) := by
        exact_mod_cast hmono
      have hcE : cEven ≤ cBallOne := by
        have : cEven ≤ cBallOne / 4 := (min_le_right _ _).trans (min_le_left _ _)
        linarith [cBallOne_pos]
      have hm_le : ((t₁ + t₂ : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show t₁ + t₂ ≤ 2 * m by omega)
      calc cEven * (2 : ℝ) ^ (2 * m)
          ≤ cBallOne * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcE (by positivity)
        _ ≤ ((t₁ + t₂ : ℕ) : ℝ) * ((boolGood z 1).card : ℝ) := hcl
        _ ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
          mul_le_mul hm_le hcard_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · -- `A.card` is odd, so `B.card` is also odd
      have hoddA : Odd A.card := Nat.not_even_iff_odd.mp hevenA
      obtain ⟨t₁, ht₁⟩ := hoddA
      have hoddB : Odd B.card := by
        refine ⟨m - 1 - t₁, ?_⟩; omega
      obtain ⟨t₂, ht₂⟩ := hoddB
      by_cases hm1 : m = 1
      · subst hm1
        have hstep := two_step_absorb_ball_one (u := z 0) (v := z 1) (w := 0)
          (hz 0) (hz 1) (by simp)
        obtain ⟨s₁, s₂, hs12⟩ := hstep
        let b₀ : Fin 2 → Bool := ![s₁, s₂]
        have hb₀ : b₀ ∈ boolGood z √2 := by
          simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and,
            norm_le_sqrt_two_iff_normSq]
          have : (∑ i : Fin 2, bSign (b₀ i) * z i) = 0 + bSign s₁ * z 0 + bSign s₂ * z 1 := by
            rw [Fin.sum_univ_two]; dsimp [b₀]; ring
          rwa [this]
        have hcard1 : 1 ≤ (boolGood z √2).card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
        have hcardR : (1 : ℝ) ≤ ((boolGood z √2).card : ℝ) := by exact_mod_cast hcard1
        have hcE : cEven ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
        push_cast; nlinarith
      · have hm2 : 2 ≤ m := by omega
        have ht_sum : t₁ + t₂ = m - 1 := by omega
        let splitA : Sum (Fin (2 * t₁)) (Fin 1) ≃ Fin A.card :=
          finSumFinEquiv.trans (finCongr ht₁.symm)
        let splitB : Sum (Fin (2 * t₂)) (Fin 1) ≃ Fin B.card :=
          finSumFinEquiv.trans (finCongr ht₂.symm)
        let eqMain : Sum (Fin (2 * t₁)) (Fin (2 * t₂)) ≃ Fin (2 * (m - 1)) :=
          finSumFinEquiv.trans (finCongr (by omega : 2 * t₁ + 2 * t₂ = 2 * (m - 1)))
        let eqRem : Sum (Fin 1) (Fin 1) ≃ Fin 2 := finSumFinEquiv
        let regroup : Sum (Fin (2 * (m - 1))) (Fin 2) ≃ Sum (Fin A.card) (Fin B.card) :=
          (eqMain.symm.sumCongr eqRem.symm).trans
            ((Equiv.sumSumSumComm _ _ _ _).trans (splitA.sumCongr splitB))
        let σ_abs : Sum (Fin (2 * (m - 1))) (Fin 2) ≃ Fin (2 * m) := regroup.trans eqAB
        let z_sub : Fin (2 * (m - 1)) → ℂ := fun x => z (σ_abs (Sum.inl x))
        have habs_le : (boolGood z_sub 1).card ≤ (boolGood z √2).card := by
          refine boolGood_card_step_absorb σ_abs z fun w hw => ?_
          rw [norm_le_one_iff_normSq] at hw
          obtain ⟨s₁, s₂, hs12⟩ := two_step_absorb_ball_one
            (hz (σ_abs (Sum.inr 0))) (hz (σ_abs (Sum.inr 1))) hw
          refine ⟨![s₁, s₂], ?_⟩
          rw [norm_le_sqrt_two_iff_normSq]
          have : w + (∑ j : Fin 2, bSign (![s₁, s₂] j) * z (σ_abs (Sum.inr j))) =
              w + bSign s₁ * z (σ_abs (Sum.inr 0)) + bSign s₂ * z (σ_abs (Sum.inr 1)) := by
            simp [Fin.sum_univ_two]; ring
          rwa [this]
        have hcl := two_clusters_even_bound (by omega : 1 ≤ t₁ + t₂) (by omega)
          eqMain z_sub (z i₁) (z i₂) (hz i₁) (hz i₂) (fun x => hz _)
          (fun a => by
            have hmem := (A.equivFin.symm (splitA (Sum.inl a))).2
            have hstep : (eqMain.symm.sumCongr eqRem.symm) (Sum.inl (eqMain (Sum.inl a))) =
                Sum.inl (Sum.inl a) := by simp
            have hEq : z_sub (eqMain (Sum.inl a)) = z (A.equivFin.symm (splitA (Sum.inl a))).1 := by
              dsimp only [z_sub, σ_abs, regroup, Equiv.trans_apply]
              rw [hstep]
              rfl
            rw [hEq]
            exact (Finset.mem_filter.mp hmem).2)
          (fun b => by
            have hmem := (B.equivFin.symm (splitB (Sum.inl b))).2
            have hstep : (eqMain.symm.sumCongr eqRem.symm) (Sum.inl (eqMain (Sum.inr b))) =
                Sum.inl (Sum.inr b) := by simp
            have hEq : z_sub (eqMain (Sum.inr b)) = z (B.equivFin.symm (splitB (Sum.inl b))).1 := by
              dsimp only [z_sub, σ_abs, regroup, Equiv.trans_apply]
              rw [hstep]
              rfl
            rw [hEq]
            exact hB_close _ hmem)
        have hcardR : ((boolGood z_sub 1).card : ℝ) ≤ ((boolGood z √2).card : ℝ) := by
          exact_mod_cast habs_le
        have hcE : cEven ≤ cBallOne / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hpow : (2 : ℝ) ^ (2 * m) = 4 * (2 : ℝ) ^ (2 * (m - 1)) := by
          have : 2 * m = 2 + 2 * (m - 1) := by omega
          rw [this, pow_add]; norm_num
        have hm_le : ((t₁ + t₂ : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          exact_mod_cast (show t₁ + t₂ ≤ 2 * m by omega)
        calc cEven * (2 : ℝ) ^ (2 * m)
            ≤ (cBallOne / 4) * (4 * (2 : ℝ) ^ (2 * (m - 1))) := by
              rw [hpow]; exact mul_le_mul_of_nonneg_right hcE (by positivity)
          _ = cBallOne * (2 : ℝ) ^ (2 * (m - 1)) := by ring
          _ ≤ ((t₁ + t₂ : ℕ) : ℝ) * ((boolGood z_sub 1).card : ℝ) := hcl
          _ ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
            mul_le_mul hm_le hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · -- Case A: `(2, 1/20)`-far (HJNS24 Lemma 3.4 + Claim 3.9)
    have hfar_all : ∀ i₁ i₂ : Fin (2 * m), ∃ k : Fin (2 * m),
        |cDot (z k) (z i₁)| < 19 / 20 ∧ |cDot (z k) (z i₂)| < 19 / 20 := by
      intro i₁ i₂
      by_contra hall; push Not at hall
      exact hclose ⟨i₁, i₂, fun k => by
        by_cases h1 : 19 / 20 ≤ |cDot (z k) (z i₁)|
        · exact Or.inl h1
        · exact Or.inr (hall k (lt_of_not_ge h1))⟩
    let i₁ : Fin (2 * m) := ⟨0, by omega⟩
    obtain ⟨i₂, hi₂₁, _⟩ := hfar_all i₁ i₁
    obtain ⟨i₃, hi₃₁, hi₃₂⟩ := hfar_all i₁ i₂
    have hcDot_self : ∀ i, cDot (z i) (z i) = 1 := fun i => by
      have := hz i; simpa [Complex.normSq_apply, cDot] using this
    have hi₂_ne₁ : i₂ ≠ i₁ := fun h => by subst h; rw [hcDot_self] at hi₂₁; norm_num at hi₂₁
    have hi₃_ne₁ : i₃ ≠ i₁ := fun h => by subst h; rw [hcDot_self] at hi₃₁; norm_num at hi₃₁
    have hi₃_ne₂ : i₃ ≠ i₂ := fun h => by subst h; rw [hcDot_self] at hi₃₂; norm_num at hi₃₂
    let ω : ℂ := star (z i₁)
    have hω : Complex.normSq ω = 1 := by simpa [ω] using hz i₁
    let z_rot : Fin (2 * m) → ℂ := fun k => ω * z k
    have hz_rot_norm : ∀ k, Complex.normSq (z_rot k) = 1 := fun k => by
      simp [z_rot, Complex.normSq_mul, hω, hz k]
    have hz_rot_0 : z_rot i₁ = 1 := by
      dsimp [z_rot, ω]
      rw [← Complex.normSq_eq_conj_mul_self, hz i₁, Complex.ofReal_one]
    have hdot_rot : ∀ a b, cDot (z_rot a) (z_rot b) = cDot (z a) (z b) := by
      intro a b
      have hsub : Complex.normSq (z_rot a - z_rot b) = Complex.normSq (z a - z b) := by
        have : z_rot a - z_rot b = ω * (z a - z b) := by dsimp [z_rot]; ring
        rw [this, Complex.normSq_mul, hω, one_mul]
      rw [normSq_sub_eq_cDot, normSq_sub_eq_cDot, hz_rot_norm a, hz_rot_norm b, hz a, hz b] at hsub
      linarith
    have hm_tail : 2 * m = (2 * m - 1) + 1 := by omega
    let tailIdx : Fin (2 * m - 1) ≃ {x : Fin (2 * m) // x ≠ i₁} :=
      { toFun := fun t => ⟨⟨t.val + 1, by omega⟩, by intro h; have := congr_arg Fin.val h; dsimp [i₁] at this; omega⟩
        invFun := fun x => ⟨x.1.val - 1, by
          have hx0 : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
          omega⟩
        left_inv := fun t => by ext; simp
        right_inv := fun x => by
          have hx0 : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
          ext; simp; omega }
    let s_tail : Fin (2 * m - 1) → Bool := fun t => decide (0 ≤ (z_rot (tailIdx t).1).im)
    let u_tail : Fin (2 * m - 1) → ℂ := fun t => bSign (s_tail t) * z_rot (tailIdx t).1
    have hu_tail_norm : ∀ t, Complex.normSq (u_tail t) = 1 := fun t => by
      dsimp [u_tail]; cases s_tail t <;> simp [bSign, hz_rot_norm]
    have hu_tail_im : ∀ t, 0 ≤ (u_tail t).im := by
      intro t; dsimp [u_tail, s_tail]
      by_cases hpos : 0 ≤ (z_rot (tailIdx t).1).im
      · simp [hpos, bSign]
      · simp [hpos, bSign]; linarith
    let π_tail : Equiv.Perm (Fin (2 * m - 1)) := Tuple.sort (fun t => -(u_tail t).re)
    have hmono_tail := Tuple.monotone_sort (fun t => -(u_tail t).re)
    let permAll : Fin (2 * m) ≃ Fin (2 * m) :=
      { toFun := fun k => if hk : k.val = 0 then i₁ else (tailIdx (π_tail ⟨k.val - 1, by omega⟩)).1
        invFun := fun x => if hx : x = i₁ then ⟨0, by omega⟩
          else ⟨(π_tail.symm (tailIdx.symm ⟨x, hx⟩)).val + 1, by
            have := (π_tail.symm (tailIdx.symm ⟨x, hx⟩)).2; omega⟩
        left_inv := fun k => by
          by_cases hk : k.val = 0
          · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
            rw [hk']; simp [i₁]
          · simp only [hk, ↓reduceDIte]
            have hne : (tailIdx (π_tail ⟨k.val - 1, by omega⟩)).1 ≠ i₁ := (tailIdx _).2
            simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            ext; simp; omega
        right_inv := fun x => by
          by_cases hx : x = i₁
          · subst hx; simp [i₁]
          · simp [hx] }
    let signAll : Fin (2 * m) → Bool := fun k =>
      if hk : k.val = 0 then true else s_tail (π_tail ⟨k.val - 1, by omega⟩)
    let v : Fin (2 * m) → ℂ := fun k => bSign (signAll k) * z_rot (permAll k)
    have hv_card : (boolGood v √2).card = (boolGood z √2).card := by
      rw [boolGood_card_perm_sign permAll signAll z_rot √2, boolGood_card_mul_unit hω z √2]
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      simp [v, signAll, permAll, bSign, hz_rot_0]
    have hv_norm : ∀ k, Complex.normSq (v k) = 1 := fun k => by
      dsimp [v]; cases signAll k <;> simp [bSign, hz_rot_norm]
    have hv_im : ∀ k, 0 ≤ (v k).im := by
      intro k
      by_cases hk : k.val = 0
      · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk', hv0]; simp
      · have : v k = u_tail (π_tail ⟨k.val - 1, by omega⟩) := by simp [v, signAll, permAll, hk, u_tail]
        rw [this]; exact hu_tail_im _
    have hv_re_le1 : ∀ k, -1 ≤ (v k).re ∧ (v k).re ≤ 1 := by
      intro k
      have hsq : (v k).re ^ 2 + (v k).im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hv_norm k
      exact ⟨by by_contra hc; nlinarith [sq_nonneg (v k).im],
             by by_contra hc; nlinarith [sq_nonneg (v k).im]⟩
    have hv_mono : ∀ k₁ k₂ : Fin (2 * m), k₁ ≤ k₂ → (v k₂).re ≤ (v k₁).re := by
      intro k₁ k₂ hle
      by_cases hk1 : k₁.val = 0
      · have hk1' : k₁ = ⟨0, by omega⟩ := Fin.ext hk1
        rw [hk1', hv0]; simp [hv_re_le1 k₂]
      · have hk2 : k₂.val ≠ 0 := by have := Fin.le_iff_val_le_val.mp hle; omega
        have ht_le : (⟨k₁.val - 1, by omega⟩ : Fin (2 * m - 1)) ≤ ⟨k₂.val - 1, by omega⟩ := by
          simp only [Fin.le_iff_val_le_val]; have := Fin.le_iff_val_le_val.mp hle; omega
        have hm' := hmono_tail ht_le
        have hv1 : v k₁ = u_tail (π_tail ⟨k₁.val - 1, by omega⟩) := by simp [v, signAll, permAll, hk1, u_tail]
        have hv2 : v k₂ = u_tail (π_tail ⟨k₂.val - 1, by omega⟩) := by simp [v, signAll, permAll, hk2, u_tail]
        rw [hv1, hv2]; simp only [Function.comp_apply] at hm'; linarith
    let idx₂ := permAll.symm i₂
    let idx₃ := permAll.symm i₃
    have hidx₂_pos : 0 < idx₂.val := by
      by_contra h0
      have h0v : idx₂.val = 0 := Nat.eq_zero_of_not_pos h0
      have h0' : idx₂ = ⟨0, by omega⟩ := Fin.ext h0v
      have happ : permAll idx₂ = i₂ := permAll.apply_symm_apply i₂
      rw [h0'] at happ
      simp [permAll] at happ
      exact hi₂_ne₁ happ.symm
    have hidx₃_pos : 0 < idx₃.val := by
      by_contra h0
      have h0v : idx₃.val = 0 := Nat.eq_zero_of_not_pos h0
      have h0' : idx₃ = ⟨0, by omega⟩ := Fin.ext h0v
      have happ : permAll idx₃ = i₃ := permAll.apply_symm_apply i₃
      rw [h0'] at happ
      simp [permAll] at happ
      exact hi₃_ne₁ happ.symm
    have hidx_ne : idx₂ ≠ idx₃ := fun h => hi₃_ne₂ (permAll.symm.injective h.symm)
    let p : Fin (2 * m) := min idx₂ idx₃
    let q : Fin (2 * m) := max idx₂ idx₃
    have hpq_set : (p = idx₂ ∧ q = idx₃) ∨ (p = idx₃ ∧ q = idx₂) := by
      rcases le_total idx₂ idx₃ with h | h
      · left; exact ⟨min_eq_left h, max_eq_right h⟩
      · right; exact ⟨min_eq_right h, max_eq_left h⟩
    have hp_pos : 0 < p.val := by
      rcases hpq_set with ⟨hp_eq, _⟩ | ⟨hp_eq, _⟩ <;> rw [hp_eq]
      · exact hidx₂_pos
      · exact hidx₃_pos
    have hpq_lt : p.val < q.val := by
      have hp_le_q : p ≤ q := min_le_max
      have hp_ne_q : p ≠ q := by
        rcases hpq_set with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ <;> rw [hp_eq, hq_eq]
        · exact hidx_ne
        · exact hidx_ne.symm
      exact Fin.lt_def.mp (lt_of_le_of_ne hp_le_q hp_ne_q)
    have habs_dot_v : ∀ k, |cDot (v k) 1| = |cDot (z (permAll k)) (z i₁)| := by
      intro k
      have h1 : |cDot (v k) 1| = |cDot (z_rot (permAll k)) (z_rot i₁)| := by
        rw [hz_rot_0]; dsimp [v, cDot]; cases signAll k <;> simp [bSign]
      rw [h1, hdot_rot]
    have habs_dot_pair : |cDot (v p) (v q)| ≤ 19 / 20 := by
      have habs_pm : ∀ a b, |cDot (v a) (v b)| = |cDot (z (permAll a)) (z (permAll b))| := by
        intro a b
        have : cDot (v a) (v b) = cDot (z_rot (permAll a)) (z_rot (permAll b)) ∨
            cDot (v a) (v b) = -cDot (z_rot (permAll a)) (z_rot (permAll b)) := by
          dsimp [v, cDot]; cases signAll a <;> cases signAll b <;> [left; right; right; left] <;>
            simp [bSign] <;> ring
        rcases this with h | h <;> simp [h, hdot_rot]
      rw [habs_pm]
      rcases hpq_set with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ <;> rw [hp_eq, hq_eq]
      · simp only [idx₂, idx₃, Equiv.apply_symm_apply]
        have hcomm : cDot (z i₂) (z i₃) = cDot (z i₃) (z i₂) := by dsimp [cDot]; ring
        rw [hcomm]; exact le_of_lt hi₃₂
      · simp only [idx₂, idx₃, Equiv.apply_symm_apply]
        exact le_of_lt hi₃₂
    have hfar_vp : |(v p).re| ≤ 19 / 20 := by
      have hc1 : cDot (v p) 1 = (v p).re := by dsimp [cDot]; ring
      rw [← hc1, habs_dot_v]
      rcases hpq_set with ⟨hp_eq, _⟩ | ⟨hp_eq, _⟩ <;> rw [hp_eq]
      · simp [idx₂]; exact le_of_lt hi₂₁
      · simp [idx₃]; exact le_of_lt hi₃₁
    have hfar_vq : |(v q).re| ≤ 19 / 20 := by
      have hc1 : cDot (v q) 1 = (v q).re := by dsimp [cDot]; ring
      rw [← hc1, habs_dot_v]
      rcases hpq_set with ⟨_, hq_eq⟩ | ⟨_, hq_eq⟩ <;> rw [hq_eq]
      · simp [idx₃]; exact le_of_lt hi₃₁
      · simp [idx₂]; exact le_of_lt hi₂₁
    let f : ℕ → ℂ := fun k => if hk : k < 2 * m then v ⟨k, hk⟩ else -1
    have hf_norm : ∀ k ≤ 2 * m, Complex.normSq (f k) = 1 := by
      intro k hk; dsimp [f]; split_ifs with h
      · exact hv_norm _
      · simp
    have hf_im : ∀ k ≤ 2 * m, 0 ≤ (f k).im := by
      intro k hk; dsimp [f]; split_ifs with h
      · exact hv_im _
      · simp
    have hf_step : ∀ k < 2 * m, (f (k + 1)).re ≤ (f k).re := by
      intro k hk
      have hk0 : k < 2 * m := hk
      by_cases hk1 : k + 1 < 2 * m
      · simp only [f, hk0, hk1, ↓reduceDIte]
        exact hv_mono ⟨k, hk0⟩ ⟨k + 1, hk1⟩ (by simp [Fin.le_iff_val_le_val])
      · simp only [f, hk0, hk1, ↓reduceDIte, Complex.neg_re, Complex.one_re]
        exact (hv_re_le1 ⟨k, hk0⟩).1
    have hseg1 := nat_chain_normSq_le f (a := 0) (b := p.val) (by omega)
      (fun k _ hk => hf_norm k (by omega)) (fun k _ hk => hf_im k (by omega))
      (fun k _ hk => hf_step k (by omega))
    have hseg2 := nat_chain_normSq_le f (a := p.val) (b := q.val) (by omega)
      (fun k _ hk => hf_norm k (by omega)) (fun k _ hk => hf_im k (by omega))
      (fun k _ hk => hf_step k (by omega))
    have hseg3 := nat_chain_normSq_le f (a := q.val) (b := 2 * m) (by omega)
      (fun k _ hk => hf_norm k hk) (fun k _ hk => hf_im k hk)
      (fun k _ hk => hf_step k hk)
    have hsplit_ico : (∑ k ∈ Finset.range (2 * m), Complex.normSq (f k - f (k + 1))) =
        (∑ k ∈ Finset.Ico 0 p.val, Complex.normSq (f k - f (k + 1))) +
        (∑ k ∈ Finset.Ico p.val q.val, Complex.normSq (f k - f (k + 1))) +
        (∑ k ∈ Finset.Ico q.val (2 * m), Complex.normSq (f k - f (k + 1))) := by
      rw [Finset.range_eq_Ico]
      symm
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le p.val) (le_of_lt hpq_lt),
          Finset.sum_Ico_consecutive _ (Nat.zero_le q.val) (le_of_lt q.2)]
    have hf0 : f 0 = 1 := by
      have h0 : 0 < 2 * m := by omega
      simp [f, h0, hv0]
    have hfp : f p.val = v p := by simp [f, p.2]
    have hfq : f q.val = v q := by simp [f, q.2]
    have hf2m : f (2 * m) = -1 := by simp [f]
    have hchord3 := three_far_chord_sum_le (u₂ := v p) (u₃ := v q) (η := 1 / 20)
      (by norm_num) (by norm_num) (hv_norm p) (hv_norm q) (hv_im p) (hv_im q)
      (hv_mono p q (le_of_lt hpq_lt))
      (by norm_num; exact hfar_vp) (by norm_num; exact hfar_vq)
      (by norm_num; exact (le_abs_self _).trans habs_dot_pair)
    have htotal_le : (∑ k ∈ Finset.range (2 * m), Complex.normSq (f k - f (k + 1))) ≤
        4 - 1 / 8000 := by
      rw [hsplit_ico]
      rw [hf0, hfp] at hseg1
      rw [hfp, hfq] at hseg2
      rw [hfq, hf2m] at hseg3
      have hpow20 : ((1 : ℝ) / 20) ^ 3 = 1 / 8000 := by norm_num
      rw [hpow20] at hchord3
      linarith
    have hev_odd := sum_range_two_mul_even_odd m (fun k => Complex.normSq (f k - f (k + 1)))
    have hev_odd' : (∑ j ∈ Finset.range m, Complex.normSq (f (2 * j) - f (2 * j + 1))) +
        (∑ j ∈ Finset.range m, Complex.normSq (f (2 * j + 1) - f (2 * j + 2))) =
        ∑ k ∈ Finset.range (2 * m), Complex.normSq (f k - f (k + 1)) := by
      convert hev_odd using 2
    have hpigeon : (∑ j ∈ Finset.range m, Complex.normSq (f (2 * j) - f (2 * j + 1))) ≤ 2 - 1 / 16000 ∨
        (∑ j ∈ Finset.range m, Complex.normSq (f (2 * j + 1) - f (2 * j + 2))) ≤ 2 - 1 / 16000 := by
      by_contra hboth; push Not at hboth
      linarith [hboth.1, hboth.2, hev_odd', htotal_le]
    have hcE : cEven ≤ cBallSqrt2 := min_le_left _ _
    have hm_le : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * m by omega)
    rcases hpigeon with hev | hodd
    · let u : Fin m → ℂ := fun j => v ⟨2 * j.val, by omega⟩
      let v' : Fin m → ℂ := fun j => v ⟨2 * j.val + 1, by omega⟩
      have hdiff_u : (∑ j : Fin m, Complex.normSq (u j - v' j)) ≤ 2 - 1 / 16000 := by
        have hcongr : (∑ j : Fin m, Complex.normSq (u j - v' j)) =
            ∑ j : Fin m, (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1))) j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h0 : 2 * j.val < 2 * m := by omega
          have h1 : 2 * j.val + 1 < 2 * m := by omega
          simp [u, v', f, h0, h1]
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1)))]
        exact hev
      have hb := paired_bound_ball_sqrt2 hm u v' (fun _ => hv_norm _) (fun _ => hv_norm _) hdiff_u
      rw [pairVec_eq_stdPairPerm v, boolGood_card_perm_sign, hv_card] at hb
      calc cEven * (2 : ℝ) ^ (2 * m)
          ≤ cBallSqrt2 * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcE (by positivity)
        _ ≤ (m : ℝ) * ((boolGood z √2).card : ℝ) := hb
        _ ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
          mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)
    · let u : Fin m → ℂ := fun j => v ⟨2 * j.val + 1, by omega⟩
      let v' : Fin m → ℂ := fun j => if hj : j.val + 1 < m then v ⟨2 * j.val + 2, by omega⟩ else -1
      have hv'_norm : ∀ j, Complex.normSq (v' j) = 1 := fun j => by
        dsimp [v']; split_ifs; exact hv_norm _; simp
      have hdiff_u : (∑ j : Fin m, Complex.normSq (u j - v' j)) ≤ 2 - 1 / 16000 := by
        have hcongr : (∑ j : Fin m, Complex.normSq (u j - v' j)) =
            ∑ j : Fin m, (fun n => Complex.normSq (f (2 * n + 1) - f (2 * n + 2))) j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : 2 * j.val + 1 < 2 * m := by omega
          by_cases hj1 : j.val + 1 < m
          · have h2 : 2 * j.val + 2 < 2 * m := by omega
            simp [u, v', f, h1, h2, hj1]
          · have h2 : ¬(2 * j.val + 2 < 2 * m) := by omega
            simp [u, v', f, h1, h2, hj1]
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun n => Complex.normSq (f (2 * n + 1) - f (2 * n + 2)))]
        exact hodd
      have hb := paired_bound_ball_sqrt2 hm u v' (fun _ => hv_norm _) hv'_norm hdiff_u
      rw [pairVec_eq_shiftPairPerm hm v hv0, boolGood_card_perm_sign, hv_card] at hb
      calc cEven * (2 : ℝ) ^ (2 * m)
          ≤ cBallSqrt2 * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcE (by positivity)
        _ ≤ (m : ℝ) * ((boolGood z √2).card : ℝ) := hb
        _ ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
          mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)

end Erdos395
