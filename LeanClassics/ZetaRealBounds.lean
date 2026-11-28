/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaRealBounds.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import Mathlib

/-!
# For real `σ > 1`, `1/(σ − 1) ≤ ζ(σ) ≤ σ/(σ − 1)`

`one_div_sub_one_le_norm_zeta` and `norm_zeta_le_div_sub_one`: for real `σ > 1`,
`1/(σ − 1) ≤ |ζ(σ)| ≤ σ/(σ − 1)`.

Proof. Mathlib's `ZetaAsymptotics.termTSum_of_lt` gives
`T(σ) = 1/(σ − 1) − Z/σ`, where `Z = ∑ 1/(n + 1)^σ = ζ(σ)` and
`T(σ) = ∑_{n ≥ 1} ∫_n^{n+1} (x − n) x^{−σ−1} dx`. Each integrand is between `0` and `x^{−σ−1}`,
so `0 ≤ T(σ) ≤ ∫_1^∞ x^{−σ−1} dx = 1/σ`.
-/

open Complex Real Set Filter Topology ZetaAsymptotics

noncomputable section

namespace LeanClassics.ZetaRealBounds

/-- One term of `T(σ)` is at most `∫_n^{n+1} x^{−σ−1} dx`. -/
lemma term_le {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    term n s ≤ ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s)) / s := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : (0 : ℝ) ∉ uIcc (n : ℝ) (n + 1) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h => by linarith [h.1]
  have hle : term n s ≤ ∫ x : ℝ in n..(n + 1), x ^ (-(s + 1)) := by
    refine intervalIntegral.integral_mono_on (by linarith) (term_welldef hn hs)
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)) fun x hx => ?_
    have hx0 : 0 < x := hn0.trans_le hx.1
    rw [rpow_neg hx0.le, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [hx.2]) (rpow_nonneg hx0.le _)
  refine hle.trans (le_of_eq ?_)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -(s + 1) + 1 = -s by ring]
  field_simp
  ring

/-- `0 ≤ T(σ) ≤ 1/σ`. -/
lemma termTSum_le {s : ℝ} (hs : 0 < s) : termTSum s ≤ 1 / s := by
  refine Real.tsum_le_of_sum_range_le (fun n => term_nonneg _ _) fun N => ?_
  have h : ∀ k ∈ Finset.range N, term (k + 1) s ≤
      ((((k : ℕ) : ℝ) + 1) ^ (-s) - ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-s)) / s := by
    intro k _
    have := term_le (n := k + 1) (by omega) hs
    push_cast at this ⊢
    exact this
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_div, Finset.sum_range_sub' (fun k : ℕ => (((k : ℕ) : ℝ) + 1) ^ (-s))]
  apply div_le_div_of_nonneg_right _ hs.le
  simp only [Nat.cast_zero, zero_add, one_rpow]
  linarith [rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (-s)]

/-- `ζ(σ)` is the real series `∑ 1/(n + 1)^σ`. -/
lemma zeta_eq_real {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- **`|ζ(σ)| ≤ σ/(σ − 1)` for real `σ > 1`.** -/
theorem norm_zeta_le_div_sub_one {σ : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ σ / (σ - 1) := by
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ :=
    tsum_nonneg fun n => by positivity
  rw [zeta_eq_real hσ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZ0]
  have hT := termTSum_of_lt hσ
  have hT0 : 0 ≤ termTSum σ := tsum_nonneg fun n => term_nonneg _ _
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  set Z := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ
  rw [hT] at hT0
  have key : 1 / σ * Z ≤ 1 / σ * (σ / (σ - 1)) := by
    have e : 1 / σ * (σ / (σ - 1)) = 1 / (σ - 1) := by field_simp
    rw [e]; linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- **`1/(σ − 1) ≤ |ζ(σ)|` for real `σ > 1`.** -/
theorem one_div_sub_one_le_norm_zeta {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ :=
    tsum_nonneg fun n => by positivity
  rw [zeta_eq_real hσ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZ0]
  have hT := termTSum_of_lt hσ
  have hσ0 : 0 < σ := by linarith
  have hT1 := termTSum_le hσ0
  have hσ1 : 0 < σ - 1 := by linarith
  set Z := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ
  rw [hT] at hT1
  have key : 1 / (σ - 1) - 1 / σ ≤ 1 / σ * Z := by linarith
  have e : 1 / (σ - 1) - 1 / σ = 1 / σ * (1 / (σ - 1)) := by field_simp; ring
  rw [e] at key
  exact le_of_mul_le_mul_left key (by positivity)

end LeanClassics.ZetaRealBounds
