/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/TrivialZeros.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Riemann (1859): outside the critical strip 0 < Re s < 1 the only zeros of ζ are the trivial zeros
−2, −4, −6, …. Mathlib proves that the trivial zeros are zeros (`riemannZeta_neg_two_mul_nat_add_one`)
but not that there are no others.

* `riemannZeta_eq_zero_iff`: ζ s = 0 ↔ s = −2(n+1) for some n, or s is a zero in the open strip.
* `riemannZeta_ofReal_eq_zero_iff`: the real zeros of ζ are exactly −2, −4, −6, … .

Proof: Re s ≥ 1 is Mathlib's `riemannZeta_ne_zero_of_one_le_re`. For Re s ≤ 0, s ≠ 0, write
s = 1 − w with Re w ≥ 1; the functional equation ζ(1 − w) = 2(2π)^{−w} Γ(w) cos(πw/2) ζ(w) has every
factor nonzero except possibly cos(πw/2), which vanishes only at odd integers w.
-/
import LeanClassics.RealZeros

open Complex

noncomputable section

namespace LeanClassics.TrivialZeros

lemma eq_neg_two_mul_of_re_nonpos {s : ℂ} (hre : s.re ≤ 0) (hz : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw1 : w ≠ 1 := by
    intro h; apply hs0; rw [hw] at h; linear_combination -h
  have hfe := riemannZeta_one_sub hwn hw1
  rw [show 1 - w = s by simp [hw], hz] at hfe
  have h2π : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    intro h
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (cpow_eq_zero_iff _ _ |>.mp h).1
  have hΓ : Gamma w ≠ 0 := Gamma_ne_zero hwn
  have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hcos : cos (Real.pi * w / 2) = 0 := by
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2π) hΓ) hc) hζ) hfe.symm
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hcos
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hwk : w = 2 * k + 1 := by
    have := hk; field_simp at this; exact this
  have hsk : s = -2 * k := by rw [hw] at hwk; linear_combination -hwk
  have hkre : (k : ℝ) ≥ 1 := by
    have h1 := congrArg Complex.re hsk
    simp at h1
    have hk0 : k ≠ 0 := by rintro rfl; apply hs0; simpa using hsk
    have hk0' : (0 : ℤ) ≤ k := by
      by_contra hneg; push Not at hneg
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      linarith
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  refine ⟨(k - 1).toNat, ?_⟩
  have hk1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hkre
    omega)
  have : ((k - 1).toNat : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hk1
  rw [this, hsk]; ring

/-- **Riemann (1859)**: every zero of ζ is either a trivial zero −2(n+1) or lies in the open
critical strip. -/
theorem riemannZeta_eq_zero_iff (s : ℂ) :
    riemannZeta s = 0 ↔
      (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) := by
  constructor
  · intro hz
    rcases le_or_gt s.re 0 with h0 | h0
    · exact Or.inl (eq_neg_two_mul_of_re_nonpos h0 hz)
    rcases lt_or_ge s.re 1 with h1 | h1
    · exact Or.inr ⟨h0, h1, hz⟩
    · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
  · rintro (⟨n, rfl⟩ | ⟨_, _, hz⟩)
    · exact riemannZeta_neg_two_mul_nat_add_one n
    · exact hz

/-- The real zeros of ζ are exactly the trivial zeros −2, −4, −6, … . -/
theorem riemannZeta_ofReal_eq_zero_iff (x : ℝ) :
    riemannZeta x = 0 ↔ ∃ n : ℕ, x = -2 * (n + 1) := by
  rw [riemannZeta_eq_zero_iff]
  constructor
  · rintro (⟨n, hn⟩ | ⟨h0, h1, hz⟩)
    · refine ⟨n, ?_⟩
      have := congrArg Complex.re hn
      simpa using this
    · simp at h0 h1
      exact absurd hz (LeanClassics.RealZeros.riemannZeta_ne_zero_of_mem_Ioo h0 h1)
  · rintro ⟨n, rfl⟩
    exact Or.inl ⟨n, by push_cast; ring⟩

end LeanClassics.TrivialZeros
