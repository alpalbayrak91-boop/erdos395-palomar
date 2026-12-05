/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 395: Measure-Free Boolean Pairing Engine (HJNS24 Lemma 2.2 & Prop 2.1)

Proves He–Juškevičius–Narayanan–Spiro Lemma 2.2 without probability measure spaces via an
explicit coordinatewise bijection `pairTripleEquiv m` between:
- `(Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool)` (two independent midpoint sign samples
  `(b₁, b₂)` plus a difference sign sample `b₃`), and
- `(Fin m → Bool) × (Fin m → Bool × Bool)` (an auxiliary coin vector `c` of cardinality `2^m`
  paired with the `(2m)`-sign assignment `(e_u, e_v)` on pairs `(u_k, v_k)`).

For every `(b₁, b₂, b₃)`:
`∑_k (bSign (b₁ k) - bSign (b₂ k)) * ((u_k + v_k) / 2) + ∑_{k : b₁ k = b₂ k} bSign (b₃ k) * (u_k - v_k)`
equals `∑_k (bSign (e_u k) * u_k + bSign (e_v k) * v_k)` identically!
-/

namespace Erdos395

open scoped BigOperators

def pSign (b : Bool) : ℂ := if b then 1 else -1

/-- Single-coordinate forward map `(s₁, s₂, s₃) ↦ (coin, (e_u, e_v))`. -/
def pairBitFwd (t : Bool × Bool × Bool) : Bool × (Bool × Bool) :=
  let s₁ := t.1
  let s₂ := t.2.1
  let s₃ := t.2.2
  if s₁ == s₂ then (s₁, (s₃, !s₃)) else (s₃, (s₁, s₁))

/-- Single-coordinate inverse map `(coin, (e_u, e_v)) ↦ (s₁, s₂, s₃)`. -/
def pairBitInv (p : Bool × (Bool × Bool)) : Bool × Bool × Bool :=
  let c := p.1
  let eu := p.2.1
  let ev := p.2.2
  if eu == ev then (eu, !eu, c) else (c, c, eu)

/-- Exact 8-element bijection `Bool³ ≃ Bool × Bool²` proved by `decide`. -/
def pairBitEquiv : (Bool × Bool × Bool) ≃ (Bool × (Bool × Bool)) where
  toFun := pairBitFwd
  invFun := pairBitInv
  left_inv := by decide
  right_inv := by decide

/-- Single-pair algebraic coupling identity: for all `s₁, s₂, s₃ : Bool` and `u, v : ℂ`,
the midpoint difference plus conditional difference equals the coupled pair signed sum. -/
theorem pairBit_sum_eq (s₁ s₂ s₃ : Bool) (u v : ℂ) :
    (pSign s₁ - pSign s₂) * ((u + v) / 2) +
      (if s₁ = s₂ then pSign s₃ * (u - v) else 0) =
    pSign (pairBitFwd (s₁, s₂, s₃)).2.1 * u +
      pSign (pairBitFwd (s₁, s₂, s₃)).2.2 * v := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [pairBitFwd, pSign] <;> ring

/-- Coordinatewise lift of `pairBitEquiv` over `Fin m`. -/
def pairTripleEquiv (m : ℕ) :
    ((Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool)) ≃
    ((Fin m → Bool) × (Fin m → (Bool × Bool))) where
  toFun t := (
    fun k => (pairBitEquiv (t.1 k, t.2.1 k, t.2.2 k)).1,
    fun k => (pairBitEquiv (t.1 k, t.2.1 k, t.2.2 k)).2)
  invFun p := (
    fun k => (pairBitEquiv.symm (p.1 k, p.2 k)).1,
    fun k => (pairBitEquiv.symm (p.1 k, p.2 k)).2.1,
    fun k => (pairBitEquiv.symm (p.1 k, p.2 k)).2.2)
  left_inv t := by
    rcases t with ⟨b₁, b₂, b₃⟩
    ext k <;> simp
  right_inv p := by
    rcases p with ⟨c, e⟩
    ext k <;> simp

/-- Full `m`-pair algebraic coupling identity across `Fin m`. -/
theorem pairTriple_sum_eq {m : ℕ} (u v : Fin m → ℂ)
    (b₁ b₂ b₃ : Fin m → Bool) :
    (∑ k : Fin m, pSign (b₁ k) * ((u k + v k) / 2) -
      ∑ k : Fin m, pSign (b₂ k) * ((u k + v k) / 2)) +
    (∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0) =
    ∑ k : Fin m,
      (pSign ((pairTripleEquiv m (b₁, b₂, b₃)).2 k).1 * u k +
       pSign ((pairTripleEquiv m (b₁, b₂, b₃)).2 k).2 * v k) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : pSign (b₁ k) * ((u k + v k) / 2) - pSign (b₂ k) * ((u k + v k) / 2) =
      (pSign (b₁ k) - pSign (b₂ k)) * ((u k + v k) / 2) := by ring
  rw [hsub]
  exact pairBit_sum_eq (b₁ k) (b₂ k) (b₃ k) (u k) (v k)

open scoped Classical in
/-- **HJNS24 Lemma 2.2 (Discrete Cardinality Form, Zero Measure Theory):**
Let `u, v : Fin m → ℂ`, `w_k = (u_k + v_k) / 2`, `d_k = u_k - v_k`, and `a, b : ℝ`.
If for every `(b₁, b₂)` at least `M` choices of `b₃ : Fin m → Bool` satisfy
`‖∑_{k : b₁ k = b₂ k} pSign (b₃ k) * d_k‖ ≤ b`, and `Q` pairs `(b₁, b₂)` satisfy
`‖∑_k pSign (b₁ k) * w_k - ∑_k pSign (b₂ k) * w_k‖ ≤ a`, then:
`Q * M ≤ 2 ^ m * #{e : Fin m → Bool × Bool | ‖∑_k (pSign (e k).1 * u_k + pSign (e k).2 * v_k)‖ ≤ a + b}`! -/
theorem pairing_coupling_card_bound {m M : ℕ} (u v : Fin m → ℂ) (a b : ℝ)
    (hM : ∀ b₁ b₂ : Fin m → Bool,
      M ≤ (Finset.univ.filter (fun b₃ : Fin m → Bool =>
        ‖∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0‖ ≤ b)).card) :
    (Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
      ‖(∑ k : Fin m, pSign (p.1 k) * ((u k + v k) / 2)) -
       (∑ k : Fin m, pSign (p.2 k) * ((u k + v k) / 2))‖ ≤ a)).card * M ≤
    2 ^ m * (Finset.univ.filter (fun e : Fin m → (Bool × Bool) =>
      ‖∑ k : Fin m, (pSign (e k).1 * u k + pSign (e k).2 * v k)‖ ≤ a + b)).card := by
  let Qa := Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
    ‖(∑ k : Fin m, pSign (p.1 k) * ((u k + v k) / 2)) -
     (∑ k : Fin m, pSign (p.2 k) * ((u k + v k) / 2))‖ ≤ a)
  let Fib (p : (Fin m → Bool) × (Fin m → Bool)) := Finset.univ.filter (fun b₃ : Fin m → Bool =>
    ‖∑ k : Fin m, if p.1 k = p.2 k then pSign (b₃ k) * (u k - v k) else 0‖ ≤ b)
  let GoodTriples := Qa.sigma Fib
  let GoodPairs := Finset.univ.filter (fun e : Fin m → (Bool × Bool) =>
    ‖∑ k : Fin m, (pSign (e k).1 * u k + pSign (e k).2 * v k)‖ ≤ a + b)
  let Target : Finset ((Fin m → Bool) × (Fin m → (Bool × Bool))) := Finset.univ ×ˢ GoodPairs
  have hcard_target : Target.card = 2 ^ m * GoodPairs.card := by
    simp [Target, Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
  have hcard_sigma : Qa.card * M ≤ GoodTriples.card := by
    rw [Finset.card_sigma]
    calc Qa.card * M = ∑ _p ∈ Qa, M := by simp
      _ ≤ ∑ p ∈ Qa, (Fib p).card := Finset.sum_le_sum fun p _ => hM p.1 p.2
  let emb : (Σ _ : (Fin m → Bool) × (Fin m → Bool), (Fin m → Bool)) →
      ((Fin m → Bool) × (Fin m → (Bool × Bool))) :=
    fun x => pairTripleEquiv m (x.1.1, x.1.2, x.2)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have heq := (pairTripleEquiv m).injective hxy
    rcases x with ⟨⟨x1, x2⟩, x3⟩
    rcases y with ⟨⟨y1, y2⟩, y3⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rfl
  have himg_sub : GoodTriples.image emb ⊆ Target := by
    intro z hz
    obtain ⟨⟨⟨b₁, b₂⟩, b₃⟩, hmem, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_sigma.mp hmem with ⟨hQa, hFib⟩
    have ha_le : ‖(∑ k : Fin m, pSign (b₁ k) * ((u k + v k) / 2)) -
        (∑ k : Fin m, pSign (b₂ k) * ((u k + v k) / 2))‖ ≤ a := (Finset.mem_filter.mp hQa).2
    have hb_le : ‖∑ k : Fin m, if b₁ k = b₂ k then pSign (b₃ k) * (u k - v k) else 0‖ ≤ b :=
      (Finset.mem_filter.mp hFib).2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [emb]
    rw [← pairTriple_sum_eq u v b₁ b₂ b₃]
    exact (norm_add_le _ _).trans (add_le_add ha_le hb_le)
  calc Qa.card * M ≤ GoodTriples.card := hcard_sigma
    _ = (GoodTriples.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ Target.card := Finset.card_le_card himg_sub
    _ = 2 ^ m * GoodPairs.card := hcard_target


end Erdos395
