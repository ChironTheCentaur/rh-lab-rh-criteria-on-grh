/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RHZetaBounds.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Under the Riemann hypothesis, ζ(s) and 1/ζ(s) are both O(|t|^ε) on each line Re s = σ with
1/2 < σ ≤ 1 (Littlewood 1912; Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2).

Proof. `RHLindelof.zeta_line_bound` (Borel–Carathéodory and Hadamard's three circles applied to a
holomorphic logarithm of ζ(2 + it + z)) gives |log ζ(σ + it)| ≤ ε log t for large t, which bounds
|ζ| by 2t^ε and |ζ|⁻¹ by 3t^ε. Negative t follow by conjugation, and the bounded range
3 ≤ |t| ≤ T by compactness, since ζ is continuous and, under RH, nonzero there.
-/
import LeanClassics.RHLindelof

open Complex Real Set Filter

noncomputable section

namespace LeanClassics.RHZetaBounds

/-- **Under RH, ζ(σ + it)^{±1} = O(|t|^ε) for 1/2 < σ ≤ 1.** -/
theorem zeta_and_inv_bound_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ε ∧ ‖riemannZeta (σ + t * I)‖⁻¹ ≤ C * |t| ^ ε := by
  have hδ0 : 0 < (σ - 1 / 2) / 2 := by linarith
  have hδ : (σ - 1 / 2) / 2 ≤ 1 / 4 := by linarith
  obtain ⟨T, hT6, hT⟩ := RHLindelof.zeta_line_bound hRH hδ0 hδ hε
  have hσδ : (1 / 2 + 2 * ((σ - 1 / 2) / 2) : ℝ) = σ := by ring
  rw [hσδ] at hT
  have hne : ∀ t : ℝ, 3 ≤ |t| → (σ : ℂ) + t * I ≠ 1 := by
    intro t ht h
    have := congrArg Complex.im h
    simp at this
    rw [this] at ht; norm_num at ht
  have hnz : ∀ t : ℝ, 3 ≤ |t| → riemannZeta (σ + t * I) ≠ 0 := fun t ht =>
    RHLindelof.zeta_ne_zero_of_RH hRH (by simpa using hσ) (hne t ht)
  set S : Set ℝ := Icc (-T) T ∩ {t | 3 ≤ |t|} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hcont : ContinuousOn (fun t : ℝ => riemannZeta (σ + t * I)) S := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) (differentiableAt_riemannZeta (hne t ht.2)).continuousAt
      hc).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hSc.exists_bound_of_continuousOn hcont
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn (hcont.inv₀ fun t ht => hnz t ht.2)
  refine ⟨max (max M₁ M₂) 3, fun t ht => ?_⟩
  have ht0 : 0 < |t| := by linarith
  have hp : 1 ≤ |t| ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hC3 : (3 : ℝ) ≤ max (max M₁ M₂) 3 := le_max_right _ _
  have hC0 : 0 ≤ max (max M₁ M₂) 3 := by linarith
  have hle : ∀ x : ℝ, x ≤ max (max M₁ M₂) 3 → x ≤ max (max M₁ M₂) 3 * |t| ^ ε := fun x hx =>
    hx.trans (le_mul_of_one_le_right hC0 hp)
  rcases le_or_gt |t| T with htT | htT
  · have hmem : t ∈ S := ⟨abs_le.mp htT, ht⟩
    have h1 := hM₁ t hmem
    have h2 : ‖riemannZeta (σ + t * I)‖⁻¹ ≤ M₂ := by
      have := hM₂ t hmem
      simpa [norm_inv] using this
    exact ⟨hle _ (h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))),
      hle _ (h2.trans (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
  have hbd : ‖riemannZeta (σ + t * I)‖ ≤ 2 * |t| ^ ε ∧
      ‖riemannZeta (σ + t * I)‖⁻¹ ≤ 3 * |t| ^ ε := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htT ⊢; exact hT t htT.le
    · rw [abs_of_neg h0] at htT ⊢
      have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
        apply Complex.ext <;> simp
      rw [← hconj, riemannZeta_conj, Complex.norm_conj]
      exact hT (-t) htT.le
  have hp0 : 0 ≤ |t| ^ ε := by positivity
  exact ⟨hbd.1.trans (mul_le_mul_of_nonneg_right (by linarith) hp0),
    hbd.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp0)⟩

end LeanClassics.RHZetaBounds
