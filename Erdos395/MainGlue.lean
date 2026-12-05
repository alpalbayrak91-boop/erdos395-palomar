/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos395.Defs
public import Erdos395.ZeroTrigCore
public import Erdos395.PairingEngine
public import Erdos395.PairingProb
public import Erdos395.EvenCase
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Erdős Problem 395: Odd-`n` Reduction and Complete Proof of `Erdos395.erdos_395`

Combines `Erdos395.EvenCase` (`even_erdos_395`), `Erdos395.ZeroTrigCore`
(`short_arc_or_far_pair`, `three_step_absorb_ball_sqrt2`), and `Erdos395.PairingProb`
(`paired_bound_ball_one`, `boolGood_card_step_absorb`) to prove `main_bound_proof`
(`Erdos395.erdos_395`).
-/

namespace Erdos395

open scoped BigOperators
open Classical

/-! ### 6. Odd Theorem & Main Theorem (`Erdos395.erdos_395`) -/

private lemma one_step_absorb_ball_one {z₀ w : ℂ} (hz₀ : Complex.normSq z₀ = 1)
    (hw : Complex.normSq w ≤ 1) :
    ∃ s : Bool, Complex.normSq (w + bSign s * z₀) ≤ 2 := by
  by_cases hdot : 0 ≤ cDot w z₀
  · refine ⟨false, ?_⟩
    simp only [bSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
    rw [normSq_sub_eq_cDot, hz₀]; linarith
  · refine ⟨true, ?_⟩
    simp only [bSign, ↓reduceIte, one_mul]
    rw [normSq_add_eq_cDot, hz₀]; linarith

noncomputable def cMain : ℝ := min (cEven / 8) (min (cBallOne / 2) (3 / 8))

private lemma cMain_pos : 0 < cMain := by
  unfold cMain
  refine lt_min (by linarith [cEven_pos]) (lt_min (by linarith [cBallOne_pos]) (by norm_num))

/-- **He–Juškevičius–Narayanan–Spiro (2024, Theorem 1.1):** Complete resolution of Erdős Problem 395. -/
theorem main_bound_proof : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z √2 : ℝ) / 2 ^ n := by
  refine ⟨cMain, cMain_pos, fun n hn z hz_norm => ?_⟩
  have hz : ∀ i, Complex.normSq (z i) = 1 := fun i => normSq_eq_one_of_norm (hz_norm i)
  rw [← boolGood_card_eq, div_le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) (by positivity)]
  suffices hmul : cMain * (2 : ℝ) ^ n ≤ (n : ℝ) * ((boolGood z √2).card : ℝ) by linarith
  by_cases heven : Even n
  · obtain ⟨m, hm_eq⟩ := heven
    have hm_eq' : n = 2 * m := by omega
    subst hm_eq'
    have hm : 1 ≤ m := by omega
    have hev := even_erdos_395 hm z hz
    have hc : cMain ≤ cEven := (min_le_left _ _).trans (by linarith [cEven_pos])
    calc cMain * (2 : ℝ) ^ (2 * m)
        ≤ cEven * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ ((2 * m : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) := hev
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, hm_eq⟩ := hodd
    subst hm_eq
    by_cases hm0 : m = 0
    · subst hm0
      let b₀ : Fin 1 → Bool := fun _ => true
      have hb₀ : b₀ ∈ boolGood z √2 := by
        simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and,
          norm_le_sqrt_two_iff_normSq, b₀, bSign, ↓reduceIte, one_mul]
        change Complex.normSq (∑ x : Fin 1, z x) ≤ 2
        rw [Fin.sum_univ_one, hz 0]; norm_num
      have hcard1 : 1 ≤ (boolGood z √2).card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
      have hcardR : (1 : ℝ) ≤ ((boolGood z √2).card : ℝ) := by exact_mod_cast hcard1
      have hc : cMain ≤ 3 / 8 := (min_le_right _ _).trans (min_le_right _ _)
      push_cast; nlinarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rcases short_arc_or_far_pair (by omega) z hz with ⟨i, j, hfar⟩ | ⟨i₀, harc⟩
      · have hij : i ≠ j := by
          intro heq; subst heq
          have : cDot (z i) (z i) = 1 := by simpa [Complex.normSq_apply, cDot] using hz i
          rw [this, abs_one] at hfar; norm_num at hfar
        have hex_k : ∃ k : Fin (2 * m + 1), k ≠ i ∧ k ≠ j := by
          have hcard_ij : ({i, j} : Finset (Fin (2 * m + 1))).card = 2 := Finset.card_pair hij
          have hlt_univ : ({i, j} : Finset (Fin (2 * m + 1))).card <
              (Finset.univ : Finset (Fin (2 * m + 1))).card := by simp [hcard_ij]; omega
          obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          exact ⟨k, hk_not⟩
        obtain ⟨k, hki, hkj⟩ := hex_k
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          obtain ⟨s₁, s₂, s₃, hs123⟩ := three_step_absorb_ball_sqrt2
            (hz i) (hz j) (hz k) hfar (w := 0) (by simp)
          let b₀ : Fin 3 → Bool := fun x => if x = i then s₁ else if x = j then s₂ else s₃
          have hb₀ : b₀ ∈ boolGood z √2 := by
            simp only [boolGood, Finset.mem_filter, Finset.mem_univ, true_and,
              norm_le_sqrt_two_iff_normSq]
            have huniv : (Finset.univ : Finset (Fin (2 * 1 + 1))) = {i, j, k} := by
              refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ {i, j, k}) ?_).symm
              rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
                  Finset.card_pair hkj.symm]
              simp
            rw [huniv, Finset.sum_insert (by simp [hij, hki.symm]),
                Finset.sum_pair hkj.symm]
            have hb_i : b₀ i = s₁ := by simp [b₀]
            have hb_j : b₀ j = s₂ := by simp [b₀, hij.symm]
            have hb_k : b₀ k = s₃ := by simp [b₀, hki, hkj]
            rw [hb_i, hb_j, hb_k]
            have hring : bSign s₁ * z i + (bSign s₂ * z j + bSign s₃ * z k) =
                0 + bSign s₁ * z i + bSign s₂ * z j + bSign s₃ * z k := by ring
            rwa [hring]
          have hcard1 : 1 ≤ (boolGood z √2).card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
          have hcardR : (1 : ℝ) ≤ ((boolGood z √2).card : ℝ) := by exact_mod_cast hcard1
          have hc : cMain ≤ 3 / 8 := (min_le_right _ _).trans (min_le_right _ _)
          push_cast; nlinarith
        · have hm2 : 2 ≤ m := by omega
          let S3 : Finset (Fin (2 * m + 1)) := {i, j, k}
          have hS3_card : S3.card = 3 := by
            dsimp [S3]
            rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
                Finset.card_pair hkj.symm]
          let Srem : Finset (Fin (2 * m + 1)) := S3ᶜ
          have hSrem_card : Srem.card = 2 * (m - 1) := by
            have := Finset.card_add_card_compl S3
            dsimp [Srem]; rw [hS3_card] at this; simp at this; omega
          let eq3 : Fin 3 ≃ {x // x ∈ S3} :=
            { toFun := ![⟨i, by simp [S3]⟩, ⟨j, by simp [S3]⟩, ⟨k, by simp [S3]⟩]
              invFun := fun x => if x.1 = i then 0 else if x.1 = j then 1 else 2
              left_inv := fun idx => by
                fin_cases idx <;> simp [hij.symm, hki, hkj]
              right_inv := fun x => by
                rcases x with ⟨x, hx⟩
                simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · simp
                · simp [hij.symm]
                · simp [hki, hkj] }
          let eqRem : Fin (2 * (m - 1)) ≃ {x // x ∈ Srem} :=
            (finCongr hSrem_card.symm).trans Srem.equivFin.symm
          let σ_abs : Sum (Fin (2 * (m - 1))) (Fin 3) ≃ Fin (2 * m + 1) :=
            (eqRem.sumCongr eq3).trans
              (((Equiv.subtypeEquivRight fun x => by simp [Srem]).sumCongr
                (Equiv.subtypeEquivRight fun _ => Finset.mem_coe.symm)).trans
                ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (S3 : Set (Fin (2 * m + 1))))))
          let z_sub : Fin (2 * (m - 1)) → ℂ := fun x => z (σ_abs (Sum.inl x))
          have habs_le : (boolGood z_sub √2).card ≤ (boolGood z √2).card := by
            refine boolGood_card_step_absorb σ_abs z fun w hw => ?_
            rw [norm_le_sqrt_two_iff_normSq] at hw
            have h0 : σ_abs (Sum.inr 0) = i := by simp [σ_abs, eq3]; rfl
            have h1 : σ_abs (Sum.inr 1) = j := by simp [σ_abs, eq3]; rfl
            have h2 : σ_abs (Sum.inr 2) = k := by simp [σ_abs, eq3]; rfl
            obtain ⟨s₁, s₂, s₃, hs123⟩ := three_step_absorb_ball_sqrt2 (hz i) (hz j) (hz k) hfar hw
            refine ⟨![s₁, s₂, s₃], ?_⟩
            rw [norm_le_sqrt_two_iff_normSq]
            have : w + (∑ idx : Fin 3, bSign (![s₁, s₂, s₃] idx) * z (σ_abs (Sum.inr idx))) =
                w + bSign s₁ * z i + bSign s₂ * z j + bSign s₃ * z k := by
              rw [Fin.sum_univ_three, h0, h1, h2]; dsimp; ring
            rwa [this]
          have hev := even_erdos_395 (by omega : 1 ≤ m - 1) z_sub (fun x => hz _)
          have hcardR : ((boolGood z_sub √2).card : ℝ) ≤ ((boolGood z √2).card : ℝ) := by
            exact_mod_cast habs_le
          have hc : cMain ≤ cEven / 8 := min_le_left _ _
          have hpow : (2 : ℝ) ^ (2 * m + 1) = 8 * (2 : ℝ) ^ (2 * (m - 1)) := by
            have : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
            rw [this, pow_add]; norm_num
          have hm_le : ((2 * (m - 1) : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * (m - 1) ≤ 2 * m + 1 by omega)
          calc cMain * (2 : ℝ) ^ (2 * m + 1)
              ≤ (cEven / 8) * (8 * (2 : ℝ) ^ (2 * (m - 1))) := by
                rw [hpow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
            _ = cEven * (2 : ℝ) ^ (2 * (m - 1)) := by ring
            _ ≤ ((2 * (m - 1) : ℕ) : ℝ) * ((boolGood z_sub √2).card : ℝ) := hev
            _ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
              mul_le_mul hm_le hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · let σ_peel : Sum (Fin (2 * m)) (Fin 1) ≃ Fin (2 * m + 1) := finSumFinEquiv
        let z_sub : Fin (2 * m) → ℂ := fun x => z (σ_peel (Sum.inl x))
        have habs_le : (boolGood z_sub 1).card ≤ (boolGood z √2).card := by
          refine boolGood_card_step_absorb σ_peel z fun w hw => ?_
          rw [norm_le_one_iff_normSq] at hw
          obtain ⟨s, hs⟩ := one_step_absorb_ball_one (hz (σ_peel (Sum.inr 0))) hw
          refine ⟨fun _ => s, ?_⟩
          rw [norm_le_sqrt_two_iff_normSq, Fin.sum_univ_one]
          exact hs
        let s_arc : Fin (2 * m) → Bool := fun x => Classical.choose (harc (σ_peel (Sum.inl x)))
        have hs_arc : ∀ x, 0 ≤ cDet (z i₀) (bSign (s_arc x) * z_sub x) ∧
            3 / 5 ≤ cDot (z i₀) (bSign (s_arc x) * z_sub x) :=
          fun x => Classical.choose_spec (harc (σ_peel (Sum.inl x)))
        let z₁ : Fin (2 * m) → ℂ := fun x => bSign (s_arc x) * z_sub x
        have hz₁_norm : ∀ x, Complex.normSq (z₁ x) = 1 := fun x => by
          dsimp [z₁, z_sub]; cases s_arc x <;> simp [bSign, hz]
        let rot : ℂ → ℂ := fun w => star (z i₀) * w
        have hrot_norm : ∀ w, Complex.normSq w = 1 → Complex.normSq (rot w) = 1 := fun w hw => by
          simp [rot, Complex.normSq_mul, hz i₀, hw]
        have hrot_re : ∀ w, (rot w).re = cDot (z i₀) w := fun w => by simp [rot, cDot]
        have hrot_im : ∀ w, (rot w).im = cDet (z i₀) w := fun w => by simp [rot, cDet]; ring
        have hrot_diff : ∀ w₁ w₂, Complex.normSq (rot w₁ - rot w₂) = Complex.normSq (w₁ - w₂) := by
          intro w₁ w₂
          have : rot w₁ - rot w₂ = star (z i₀) * (w₁ - w₂) := by dsimp [rot]; ring
          rw [this, Complex.normSq_mul]; simp [hz i₀]
        let π : Equiv.Perm (Fin (2 * m)) := Tuple.sort (fun x => -(rot (z₁ x)).re)
        have hmono := Tuple.monotone_sort (fun x => -(rot (z₁ x)).re)
        let z₂ : Fin (2 * m) → ℂ := fun x => z₁ (π x)
        let u : Fin m → ℂ := fun j => z₂ ⟨2 * j.val, by omega⟩
        let v : Fin m → ℂ := fun j => z₂ ⟨2 * j.val + 1, by omega⟩
        let f : ℕ → ℂ := fun k => if hk : k < 2 * m then rot (z₂ ⟨k, hk⟩) else 1
        have hpair_le : (∑ j : Fin m, Complex.normSq (u j - v j)) ≤
            ∑ k ∈ Finset.Ico 0 (2 * m - 1), Complex.normSq (f k - f (k + 1)) := by
          have hcongr : (∑ j : Fin m, Complex.normSq (u j - v j)) =
              ∑ j : Fin m, (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1))) j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h0 : 2 * j.val < 2 * m := by omega
            have h1 : 2 * j.val + 1 < 2 * m := by omega
            simp only [u, v, f, h0, h1, ↓reduceDIte]
            exact (hrot_diff _ _).symm
          rw [hcongr, Fin.sum_univ_eq_sum_range (fun n => Complex.normSq (f (2 * n) - f (2 * n + 1)))]
          let emb : ℕ ↪ ℕ := ⟨fun j => 2 * j, fun a b h => by dsimp at h; omega⟩
          have himg : Finset.map emb (Finset.range m) ⊆ Finset.Ico 0 (2 * m - 1) := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hj' := Finset.mem_range.mp hj
            rw [Finset.mem_Ico]; change 0 ≤ 2 * j ∧ 2 * j < 2 * m - 1; omega
          calc (∑ j ∈ Finset.range m, Complex.normSq (f (2 * j) - f (2 * j + 1)))
              = ∑ x ∈ Finset.map emb (Finset.range m), Complex.normSq (f x - f (x + 1)) := by
                rw [Finset.sum_map]; rfl
            _ ≤ ∑ k ∈ Finset.Ico 0 (2 * m - 1), Complex.normSq (f k - f (k + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Complex.normSq_nonneg _
        have hchain := nat_chain_normSq_le f (a := 0) (b := 2 * m - 1) (by omega)
          (fun k _ hk => by
            have hk' : k < 2 * m := by omega
            simp only [f, hk', ↓reduceDIte]; exact hrot_norm _ (hz₁_norm _))
          (fun k _ hk => by
            have hk' : k < 2 * m := by omega
            simp only [f, hk', ↓reduceDIte, hrot_im]; exact (hs_arc _).1)
          (fun k _ hk => by
            have hk0 : k < 2 * m := by omega
            have hk1 : k + 1 < 2 * m := by omega
            simp only [f, hk0, hk1, ↓reduceDIte]
            have hle : (⟨k, hk0⟩ : Fin (2 * m)) ≤ ⟨k + 1, hk1⟩ := by simp [Fin.le_iff_val_le_val]
            have hm' := hmono hle
            simp only [Function.comp_apply] at hm' ⊢; linarith)
        have hend_le : Complex.normSq (f 0 - f (2 * m - 1)) ≤ 4 / 5 := by
          have h0 : 0 < 2 * m := by omega
          have h1 : 2 * m - 1 < 2 * m := by omega
          simp only [f, h0, h1, ↓reduceDIte]
          let ua := rot (z₂ ⟨0, h0⟩)
          let ub := rot (z₂ ⟨2 * m - 1, h1⟩)
          have hua_norm : Complex.normSq ua = 1 := hrot_norm _ (hz₁_norm _)
          have hub_norm : Complex.normSq ub = 1 := hrot_norm _ (hz₁_norm _)
          have hua_im : 0 ≤ ua.im := by dsimp [ua]; rw [hrot_im]; exact (hs_arc _).1
          have hub_im : 0 ≤ ub.im := by dsimp [ub]; rw [hrot_im]; exact (hs_arc _).1
          have hua_re_le1 : ua.re ≤ 1 := by
            have hsq : ua.re ^ 2 + ua.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hua_norm
            by_contra hc; nlinarith [sq_nonneg ua.im]
          have hub_re_ge : 3 / 5 ≤ ub.re := by dsimp [ub]; rw [hrot_re]; exact (hs_arc _).2
          have hre_ba : ub.re ≤ ua.re := by
            have hle : (⟨0, h0⟩ : Fin (2 * m)) ≤ ⟨2 * m - 1, h1⟩ := by simp [Fin.le_iff_val_le_val]
            have hm' := hmono hle
            simp only [Function.comp_apply] at hm'
            dsimp [ua, ub]; linarith
          have hob := semicircle_obtuse_normSq_le (u := 1) (v := ua) (w := ub)
            (by simp) hua_norm hub_norm (by simp) hua_im hub_im
            (by simpa using hua_re_le1) hre_ba
          have h1ua : 0 ≤ Complex.normSq (1 - ua) := Complex.normSq_nonneg _
          have h1ub : Complex.normSq (1 - ub) ≤ 4 / 5 := by
            rw [normSq_sub_eq_cDot, Complex.normSq_one, hub_norm]
            have : cDot 1 ub = ub.re := by dsimp [cDot]; ring
            linarith
          change Complex.normSq (ua - ub) ≤ 4 / 5
          linarith
        have hdiff_uv : (∑ j : Fin m, Complex.normSq (u j - v j)) ≤ 4 / 5 :=
          hpair_le.trans (hchain.trans hend_le)
        have hb := paired_bound_ball_one hm1 u v (fun _ => hz₁_norm _) (fun _ => hz₁_norm _) hdiff_uv
        have hpv : pairVec u v =
            fun x => bSign (s_arc (π (stdPairPerm m x))) * z_sub ((stdPairPerm m).trans π x) := by
          have hp := pairVec_eq_stdPairPerm z₂
          ext x; rw [hp]; simp [z₂, z₁, bSign]
        rw [hpv, boolGood_card_perm_sign] at hb
        have hcardR : ((boolGood z_sub 1).card : ℝ) ≤ ((boolGood z √2).card : ℝ) := by
          exact_mod_cast habs_le
        have hc : cMain ≤ cBallOne / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
          rw [pow_succ]; ring
        have hm_le : (m : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * m + 1 by omega)
        calc cMain * (2 : ℝ) ^ (2 * m + 1)
            ≤ (cBallOne / 2) * (2 * (2 : ℝ) ^ (2 * m)) := by
              rw [hpow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = cBallOne * (2 : ℝ) ^ (2 * m) := by ring
          _ ≤ (m : ℝ) * ((boolGood z_sub 1).card : ℝ) := hb
          _ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((boolGood z √2).card : ℝ) :=
            mul_le_mul hm_le hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Erdos395
