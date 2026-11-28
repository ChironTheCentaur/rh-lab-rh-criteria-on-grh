/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZeroSums.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Classical sums over the nontrivial zeros ρ = β + iγ (γ > 0, counted with multiplicity), consequences
of the zero count:
* `summable_mult_div_im_sq`: ∑ m_ρ / γ² converges (from the local count N(t, t+1] = O(log t));
* `not_summable_mult_div_im`: ∑ m_ρ / γ diverges (from N(T) ≥ T log T / (4π) for large T).
Both are stated over the subtype of zeros of Mathlib's `riemannZeta` in the critical strip with
positive imaginary part, with m_ρ = `(analyticOrderAt riemannZeta ρ).toNat`.
-/
import LeanClassics.Corollaries

open Filter Asymptotics
open Zeta23 Zeta23.RvM

noncomputable section

namespace LeanClassics.RvM

/-- Zeros of ζ in the critical strip with positive ordinate. -/
abbrev UpperZero : Type := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im}

lemma mem_zerosIn_of_upper (ρ : UpperZero) {T : ℝ} (hT : ρ.1.im ≤ T) : ρ.1 ∈ zerosIn 0 T :=
  ⟨⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2.1⟩, ρ.2.2.2.2, hT⟩

lemma upper_of_mem_zerosIn {ρ : ℂ} {a b : ℝ} (ha : 0 ≤ a) (h : ρ ∈ zerosIn a b) :
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im :=
  ⟨h.1.1, h.1.2.1, h.1.2.2, lt_of_le_of_lt ha h.2.1⟩

/-- Window sum ∑_{ρ ∈ zerosIn a b} w ρ as a Finset sum. -/
def W (w : ℂ → ℝ) (a b : ℝ) : ℝ := ∑ ρ ∈ (zerosIn_finite a b).toFinset, w ρ

lemma W_add (w : ℂ → ℝ) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    W w a c = W w a b + W w b c := by
  unfold W
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ρ; simp [zerosIn_union h1 h2]
  · rw [Finset.disjoint_left]
    intro ρ h h'
    simp only [Set.Finite.mem_toFinset] at h h'
    exact absurd h.2.2 (not_le.2 h'.2.1)

lemma Ncount_eq_sum (a b : ℝ) :
    (Ncount a b : ℝ) = ∑ ρ ∈ (zerosIn_finite a b).toFinset, (zeroMult ρ : ℝ) := by
  unfold Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b)]
  push_cast; rfl

/-- The weight m_ρ / γ². -/
def w2 (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) / ρ.im ^ 2

lemma W_w2_window {n : ℕ} (hn : 1 ≤ n) {A₀ : ℝ}
    (hA : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    W w2 n (n + 1) ≤ A₀ * Real.log ((n : ℝ) + 3) / (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : W w2 n (n + 1) ≤ (Ncount n (n + 1) : ℝ) / (n : ℝ) ^ 2 := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold w2
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have : (n : ℝ) < ρ.im := hρ.2.1
    nlinarith
  refine hle.trans ?_
  have := hA n
  rw [abs_of_nonneg (by positivity)] at this
  exact div_le_div_of_nonneg_right this (by positivity)

/-- **∑ m_ρ / γ² converges.** -/
theorem summable_mult_div_im_sq :
    Summable (fun ρ : UpperZero => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2) := by
  obtain ⟨A₀, hA₀1, hA⟩ := zeta_local_zero_count
  set g : ℕ → ℝ := fun k => A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ 2 with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]; have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    positivity
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le hg0 (fun k => ?_)
      ((Real.summable_nat_rpow_inv.mpr (show (1:ℝ) < 3 / 2 by norm_num)).mul_left (4 * A₀))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hg]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog : Real.log ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hsq : ((k : ℝ) + 3) ^ (1 / 2 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have h4 : ((k : ℝ) + 3) ≤ 4 * k := by linarith
      calc ((k : ℝ) + 3) ^ (1 / 2 : ℝ) ≤ (4 * (k : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h4 (by norm_num)
        _ = 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            congr 1
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hkpos : (0 : ℝ) < k := by linarith
    have hpow : (k : ℝ) ^ (2 : ℕ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    simp only [hg]
    rw [hpow, div_eq_mul_inv, mul_inv]
    have ha : 0 < (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hkpos _
    have hb : 0 ≤ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
    have hl : Real.log ((k : ℝ) + 3) ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have : ((k : ℝ) + 3) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((k : ℝ) + 3) ^ (1 / 2 : ℝ) := by ring
      linarith
    have hl' : Real.log ((k : ℝ) + 3) * ((k : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ha]; exact hl
    have hA0 : 0 ≤ A₀ := by linarith
    calc A₀ * Real.log ((k : ℝ) + 3) * (((k : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹)
        = A₀ * (Real.log ((k : ℝ) + 3) * ((k : ℝ) ^ (1 / 2 : ℝ))⁻¹) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          ring
      _ ≤ A₀ * 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by gcongr
      _ = 4 * A₀ * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
  -- window sums are bounded by W(0,1) + ∑' g
  have hW0 : ∀ n : ℕ, W w2 0 ((n : ℝ) + 1) ≤ W w2 0 1 + ∑ k ∈ Finset.range (n + 1), g k := by
    intro n
    induction n with
    | zero => simp [hg]
    | succ n ih =>
      have hsplit := W_add w2 (a := 0) (b := (n : ℝ) + 1) (c := ((n + 1 : ℕ) : ℝ) + 1)
        (by positivity) (by push_cast; linarith)
      have hwin := W_w2_window (n := n + 1) (by omega) hA
      push_cast at hsplit hwin ⊢
      rw [hsplit, Finset.sum_range_succ]
      have : g (n + 1) = A₀ * Real.log ((n : ℝ) + 1 + 3) / ((n : ℝ) + 1) ^ 2 := by
        simp only [hg]; push_cast; ring_nf
      rw [this]
      linarith
  set B : ℝ := W w2 0 1 + ∑' k, g k with hB
  have hWB : ∀ n : ℕ, W w2 0 ((n : ℝ) + 1) ≤ B := fun n =>
    (hW0 n).trans (by
      have := hgs.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hg0 k)
      simp only [hB]; linarith)
  have hw2nn : ∀ ρ : ℂ, 0 ≤ w2 ρ := fun ρ => by unfold w2; positivity
  refine summable_of_sum_le (c := B) (fun ρ => by positivity) (fun u => ?_)
  set n : ℕ := ⌈∑ x ∈ u, x.1.im⌉₊ with hn
  have hsub : u.map (Function.Embedding.subtype _) ⊆ (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset := by
    intro ρ hρ
    rw [Finset.mem_map] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    rw [Set.Finite.mem_toFinset]
    refine mem_zerosIn_of_upper x ?_
    have h1 : x.1.im ≤ ∑ y ∈ u, y.1.im :=
      Finset.single_le_sum (f := fun y : UpperZero => y.1.im) (fun y _ => y.2.2.2.2.le) hx
    have h2 : ∑ y ∈ u, y.1.im ≤ n := Nat.le_ceil _
    linarith
  calc ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) / x.1.im ^ 2
      = ∑ ρ ∈ u.map (Function.Embedding.subtype _), w2 ρ := by
        rw [Finset.sum_map]; rfl
    _ ≤ W w2 0 ((n : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hw2nn ρ)
    _ ≤ B := hWB n

/-- **∑ m_ρ / γ diverges.** -/
theorem not_summable_mult_div_im :
    ¬ Summable (fun ρ : UpperZero => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im) := by
  intro hs
  set S : ℝ := ∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im
  have hlo : (fun T => (Ncount 0 T : ℝ) - G T) =o[atTop] G :=
    (Ncount_sub_F_isBigO.trans_isLittleO log_isLittleO_G).add F_sub_G_isLittleO
      |>.congr_left (fun T => by ring)
  obtain ⟨T₂, hT₂⟩ := (hlo.bound (by norm_num : (0:ℝ) < 1 / 2) |>.and
    (eventually_ge_atTop (1:ℝ))).exists_forall_of_atTop
  set T : ℝ := max T₂ (Real.exp (4 * Real.pi * S + 1)) with hTdef
  obtain ⟨h2, hT1⟩ := hT₂ T (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have hG : 0 ≤ G T := by unfold G; have := Real.log_nonneg hT1; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG] at h2
  have hN : G T / 2 ≤ (Ncount 0 T : ℝ) := by
    have := neg_abs_le ((Ncount 0 T : ℝ) - G T); linarith
  -- the window sum of m/γ is at least N(T)/T and at most S
  set w1 : ℂ → ℝ := fun ρ => (zeroMult ρ : ℝ) / ρ.im with hw1
  have hlow : (Ncount 0 T : ℝ) / T ≤ W w1 0 T := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    simp only [hw1]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρ.2.1 hρ.2.2
  have hup : W w1 0 T ≤ S := by
    have hp : ∀ ρ ∈ (zerosIn_finite 0 T).toFinset,
        riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im := fun ρ hρ =>
      upper_of_mem_zerosIn le_rfl ((Set.Finite.mem_toFinset _).mp hρ)
    rw [W, ← Finset.sum_subtype_of_mem _ hp]
    exact hs.sum_le_tsum _ (fun ρ _ => by
      have := ρ.2.2.2.2; positivity)
  have hGT : G T / 2 / T = Real.log T / (4 * Real.pi) := by
    unfold G; field_simp; ring
  have hlogT : 4 * Real.pi * S + 1 ≤ Real.log T := by
    rw [← Real.log_exp (4 * Real.pi * S + 1)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hchain : Real.log T / (4 * Real.pi) ≤ S := by
    rw [← hGT]
    exact (div_le_div_of_nonneg_right hN hTpos.le).trans (hlow.trans hup)
  have hπ : 0 < 4 * Real.pi := by positivity
  rw [div_le_iff₀ hπ] at hchain
  nlinarith

end LeanClassics.RvM
