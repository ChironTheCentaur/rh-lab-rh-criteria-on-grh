/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZeroSumConstant.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
The classical constant in the Hadamard product of ξ (Davenport, Multiplicative Number Theory, ch. 12):

  ∑_ρ m_ρ · Re(1/ρ) = 1 + γ/2 − (1/2) log 4π   (≈ 0.0230957),

summed over the distinct nontrivial zeros ρ of ζ (0 < Re ρ < 1, both signs of Im ρ), with
m_ρ = `(analyticOrderAt riemannZeta ρ).toNat` and γ the Euler–Mascheroni constant. The sum converges
absolutely (each term is nonnegative), so it is a `HasSum`, not a symmetric-limit statement.

Proof: zeta23's Re ξ'/ξ(s) = ∑ m_ρ (σ − β)/|s − ρ|² at s = 1, the reflection ρ ↦ 1 − ρ̄ of the zero
set, and ξ'(1)/ξ(1) = Λ₀(1) = 1 + (γ − log 4π)/2 from Mathlib's `completedRiemannZeta₀_one`.
-/
import LeanClassics.Lagarias

open Complex

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- Nontrivial zeros of ζ: zeros in the open critical strip. -/
abbrev StripZero : Type := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

lemma logDeriv_xi_one : logDeriv xi 1 = completedRiemannZeta₀ 1 := by
  have hp : HasDerivAt (fun s : ℂ => s * (s - 1) / 2) (1 / 2) 1 := by
    have := ((hasDerivAt_id' (1 : ℂ)).mul ((hasDerivAt_id' (1 : ℂ)).sub_const 1)).div_const 2
    exact this.congr_deriv (by norm_num)
  have hΛ := differentiable_completedZeta₀.differentiableAt (x := (1 : ℂ)) |>.hasDerivAt
  have hd : HasDerivAt xi (1 / 2 * completedRiemannZeta₀ 1) 1 := by
    have := (hp.mul hΛ).add_const (1 / 2 : ℂ)
    exact this.congr_deriv (by ring)
  rw [logDeriv_apply, hd.deriv, xi_one]
  field_simp

lemma re_completedRiemannZeta₀_one :
    (completedRiemannZeta₀ 1).re
      = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  rw [completedRiemannZeta₀_one]
  have : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  simp only [this, Complex.add_re, Complex.div_re, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re]
  norm_num
  ring

/-- **Davenport's constant**: ∑_ρ m_ρ Re(1/ρ) = 1 + γ/2 − (1/2) log 4π over the nontrivial zeros of ζ,
counted with multiplicity, as an (absolutely convergent) `HasSum`. -/
theorem hasSum_re_inv_zeros :
    HasSum (fun ρ : StripZero => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (1 / ρ.1).re)
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) := by
  have hxi : xi 1 ≠ 0 := by rw [xi_one]; norm_num
  have hS := summable_re_one_div hxi
  have hT := re_logDeriv_xi_eq_tsum hxi
  rw [logDeriv_xi_one, re_completedRiemannZeta₀_one] at hT
  have hH : HasSum (fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * (((1 : ℂ).re - (ρ : ℂ).re) / Complex.normSq (1 - ρ)))
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) := by
    rw [hT]; exact hS.hasSum
  let f : zetaZeroConfig.carrier → ℝ := fun ρ => (zeroMult ρ : ℝ) * (1 / (ρ : ℂ)).re
  have hf : (fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * (((1 : ℂ).re - (ρ : ℂ).re) / Complex.normSq (1 - ρ)))
      = f ∘ reflectEquiv := by
    funext ρ
    have hm : zeroMult (reflect (ρ : ℂ)) = zeroMult ρ := zetaZeroConfig.mult_reflect ρ ρ.2
    simp only [Function.comp_apply, f, reflectEquiv, Equiv.coe_fn_mk]
    rw [hm]
    congr 1
    simp only [reflect]
    have h1 : (1 : ℂ) - (starRingEnd ℂ) ρ = (starRingEnd ℂ) (1 - ρ) := by simp
    rw [h1, one_div, Complex.inv_re, Complex.normSq_conj, Complex.conj_re]
    simp [div_eq_mul_inv]
  rw [hf, Equiv.hasSum_iff] at hH
  exact hH
