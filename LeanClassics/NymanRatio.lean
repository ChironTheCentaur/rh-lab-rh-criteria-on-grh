/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/NymanRatio.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Under the Riemann hypothesis, |ζ| grows by at most a power of |t| when the line Re s = 1/2 + ε is
moved to Re s = 1/2: there is K with

  |ζ(1/2 + it)| ≤ |ζ(1/2 + ε + it)| · exp(K ε log(|t| + 3))      (0 < ε ≤ 1/4, t real).

Proof. For 1/2 < σ ≤ 3/4, ζ′/ζ = ξ′/ξ − 1/s − 1/(s − 1) − Γℝ′/Γℝ (`ZeroSum.logDeriv_riemannZeta_eq`),
Re ξ′/ξ > 0 under RH (Lagarias, `Lagarias.rh_imp_pos`), |1/s| ≤ 2, |1/(s − 1)| ≤ 4, and
|Γℝ′/Γℝ(s)| ≤ log(|t| + 3) + 5 for |t| ≥ 2 (zeta23's `norm_logDeriv_Gammaℝ_le_log`), bounded on the
compact rest. So Re ζ′/ζ(σ + it) ≥ −K log(|t| + 3), and σ ↦ |ζ(σ + it)|² e^{2Kσ log(|t|+3)} is
nondecreasing on [1/2, 1/2 + ε].
-/
import LeanClassics.Lagarias
import LeanClassics.ZetaPartialFractions
import LeanClassics.RHLindelof
import Zeta23.XiPrime.ZeroCount.Y

open Complex Set Filter Topology

noncomputable section

namespace LeanClassics.Nyman.Ratio

/-- `logDeriv Γℝ` is bounded on `[1/2, 3/4] × [−2, 2]`. -/
lemma logDeriv_Gammaℝ_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 4 →
    |s.im| ≤ 2 → ‖logDeriv Gammaℝ s‖ ≤ B := by
  set S : Set ℂ := (Icc (1 / 2 : ℝ) (3 / 4)) ×ℂ (Icc (-2 : ℝ) 2) with hS
  have hc : IsCompact S := (isCompact_Icc).reProdIm isCompact_Icc
  have hcont : ContinuousOn (logDeriv Gammaℝ) S := by
    refine (Zeta23.RvM.logDeriv_Gammaℝ_differentiableOn.continuousOn).mono ?_
    intro s hs
    simp only [hS, mem_reProdIm, mem_Icc] at hs
    show 0 < s.re
    linarith [hs.1.1]
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, fun s h1 h2 h3 => ?_⟩
  have : s ∈ S := by
    simp only [hS, mem_reProdIm, mem_Icc]
    exact ⟨⟨h1, h2⟩, abs_le.mp h3⟩
  exact (hB s this).trans (le_max_left _ _)

lemma log_ge_one (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith [abs_nonneg t]

/-- Under RH: `Re ζ′/ζ(σ + it) ≥ −K log(|t| + 3)` for `1/2 < σ ≤ 3/4`. -/
lemma re_logDeriv_lower (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 3 / 4 →
      -(K * Real.log (|t| + 3)) ≤ (logDeriv riemannZeta ((σ : ℂ) + t * I)).re := by
  obtain ⟨B, hB0, hB⟩ := logDeriv_Gammaℝ_bdd
  refine ⟨12 + B, by positivity, fun σ t hσ hσ' => ?_⟩
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  have hz : riemannZeta s ≠ 0 := RHLindelof.zeta_ne_zero_of_RH hRH (by rw [hre]; exact hσ) hs1
  have hxi : Zeta23.XiPrime.xi s ≠ 0 := by
    have := ZeroSum.riemannZeta_eq_xi hs0 hs1
    intro e; rw [e] at this; simp at this; exact hz this
  have hpos : 0 < (logDeriv Zeta23.XiPrime.xi s).re :=
    Lagarias.rh_imp_pos hRH (by rw [hre]; exact hσ) hxi
  rw [ZeroSum.logDeriv_riemannZeta_eq hs0 hs1 hz]
  have hL := log_ge_one t
  -- |1/s| ≤ 2
  have h1 : ‖1 / s‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs0)]
    have : σ ≤ ‖s‖ := by rw [← hre]; exact Complex.re_le_norm s
    linarith
  -- |1/(s − 1)| ≤ 4
  have h2 : ‖1 / (s - 1)‖ ≤ 4 := by
    have hs10 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs10)]
    have : 1 - σ ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hre, Complex.one_re] at this
      rw [abs_sub_comm] at this
      linarith [le_abs_self (1 - σ)]
    linarith
  -- |Γℝ′/Γℝ(s)| ≤ log(|t| + 3) + 5 + B
  have h3 : ‖logDeriv Gammaℝ s‖ ≤ Real.log (|t| + 3) + 5 + B := by
    rcases le_or_gt 2 |t| with ht | ht
    · have := Zeta23.XiPrime.ZeroCount.norm_logDeriv_Gammaℝ_le_log (s := s)
        (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; exact ht)
      rw [him] at this; linarith
    · have := hB s (by rw [hre]; linarith) (by rw [hre]; exact hσ') (by rw [him]; exact ht.le)
      have : 0 ≤ Real.log (|t| + 3) := by linarith
      linarith
  have e1 := Complex.re_le_norm (1 / s)
  have e2 := Complex.re_le_norm (1 / (s - 1))
  have e3 := Complex.re_le_norm (logDeriv Gammaℝ s)
  simp only [Complex.sub_re]
  nlinarith

/-- **The ratio bound.** Under RH there is `K` with
`|ζ(1/2 + it)| ≤ |ζ(1/2 + ε + it)| · exp(K ε log(|t| + 3))` for `0 < ε ≤ 1/4`. -/
theorem norm_zeta_half_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ‖riemannZeta ((1 / 2 : ℂ) + t * I)‖ ≤
        ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + t * I)‖ *
          Real.exp (K * ε * Real.log (|t| + 3)) := by
  obtain ⟨K, hK0, hK⟩ := re_logDeriv_lower hRH
  refine ⟨K, hK0, fun t ε hε hε4 => ?_⟩
  set a : ℝ := K * Real.log (|t| + 3) with ha
  have ha0 : 0 ≤ a := mul_nonneg hK0 (by linarith [log_ge_one t])
  set p : ℝ → ℂ := fun σ => (σ : ℂ) + t * I with hp
  have hp1 : ∀ σ : ℝ, σ < 1 → p σ ≠ 1 := fun σ hσ h => by
    have := congrArg Complex.re h; simp [hp] at this; linarith
  set v : ℝ → ℝ := fun σ => ‖riemannZeta (p σ)‖ ^ 2 * Real.exp (2 * a * σ) with hv
  have hderiv : ∀ σ : ℝ, σ < 1 → HasDerivAt v
      ((2 * inner ℝ (riemannZeta (p σ)) (deriv riemannZeta (p σ))) * Real.exp (2 * a * σ) +
        ‖riemannZeta (p σ)‖ ^ 2 * (Real.exp (2 * a * σ) * (2 * a))) σ := by
    intro σ hσ
    have hd : DifferentiableAt ℂ riemannZeta (p σ) := differentiableAt_riemannZeta (hp1 σ hσ)
    have h := (hd.hasDerivAt.comp (σ : ℂ) ((hasDerivAt_id (σ : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    have hn := h.comp_ofReal.norm_sq
    have he : HasDerivAt (fun σ : ℝ => Real.exp (2 * a * σ)) (Real.exp (2 * a * σ) * (2 * a)) σ := by
      have := ((hasDerivAt_id σ).const_mul (2 * a)).exp
      simpa [mul_comm] using this
    exact hn.mul he
  have hmono : MonotoneOn v (Icc (1 / 2) (1 / 2 + ε)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro σ hσ
      exact (hderiv σ (by linarith [hσ.2])).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Icc] at hσ
      exact (hderiv σ (by linarith [hσ.2])).differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [interior_Icc] at hσ
      rw [(hderiv σ (by linarith [hσ.2])).deriv]
      have hre : (p σ).re = σ := by simp [hp]
      have hz : riemannZeta (p σ) ≠ 0 :=
        RHLindelof.zeta_ne_zero_of_RH hRH (by rw [hre]; exact hσ.1) (hp1 σ (by linarith [hσ.2]))
      have hinner : inner ℝ (riemannZeta (p σ)) (deriv riemannZeta (p σ)) =
          Complex.normSq (riemannZeta (p σ)) * (logDeriv riemannZeta (p σ)).re := by
        have hd : deriv riemannZeta (p σ) = riemannZeta (p σ) * logDeriv riemannZeta (p σ) := by
          rw [logDeriv_apply, mul_div_cancel₀ _ hz]
        rw [Complex.inner, hd, mul_comm (riemannZeta (p σ)), mul_assoc, Complex.mul_conj,
          Complex.re_mul_ofReal, mul_comm]
      have hlow := hK σ t hσ.1 (by linarith [hσ.2])
      rw [hinner, Complex.normSq_eq_norm_sq]
      have hE := Real.exp_pos (2 * a * σ)
      have hN := sq_nonneg ‖riemannZeta (p σ)‖
      have : 0 ≤ (logDeriv riemannZeta (p σ)).re + a := by
        simp only [hp] at hlow ⊢; linarith
      have : 0 ≤ ‖riemannZeta (p σ)‖ ^ 2 * Real.exp (2 * a * σ) *
          (2 * ((logDeriv riemannZeta (p σ)).re + a)) := by positivity
      nlinarith
  have hle := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + ε)
  simp only [hv] at hle
  have hp0 : p (1 / 2) = (1 / 2 : ℂ) + t * I := by simp [hp]
  rw [hp0] at hle
  have e : Real.exp (2 * a * (1 / 2 + ε)) = Real.exp (2 * a * (1 / 2)) *
      Real.exp (a * ε) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e] at hle
  have hE := Real.exp_pos (2 * a * (1 / 2))
  have hsq : ‖riemannZeta ((1 / 2 : ℂ) + t * I)‖ ^ 2 ≤
      (‖riemannZeta (p (1 / 2 + ε))‖ * Real.exp (a * ε)) ^ 2 := by
    rw [mul_pow]
    nlinarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hpe : p (1 / 2 + ε) = (((1 / 2 + ε : ℝ) : ℂ) + t * I) := rfl
  rw [hpe] at this
  calc _ ≤ _ := this
    _ = _ := by rw [ha]; ring_nf
