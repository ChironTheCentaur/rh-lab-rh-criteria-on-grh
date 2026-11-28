/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaPartialFractions.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
The partial-fraction expansion of ζ′/ζ (Davenport, Multiplicative Number Theory, ch. 12, (17)):
for s ≠ 0, 1 with ζ(s) ≠ 0,

  ζ′(s)/ζ(s) = B − 1/s − 1/(s − 1) − Γℝ′(s)/Γℝ(s) + ∑_ρ m_ρ (1/(s − ρ) + 1/ρ),

B = −(1 + γ/2 − ½ log 4π), Γℝ(s) = π^{−s/2} Γ(s/2) (Mathlib's `Complex.Gammaℝ`), the sum over the distinct
zeros of ζ in the open critical strip with multiplicities.

Proof: ζ(s) = 2ξ(s)/(s(s − 1)) · Γℝ(s)⁻¹ for s ≠ 0, 1, with 1/Γℝ entire; take logarithmic
derivatives and insert Hadamard's partial fractions for ξ′/ξ (`hasSum_logDeriv_ξ`).
-/
import LeanClassics.Hadamard

open Complex Filter Topology

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

lemma Gammaℝ_ne_zero_of_zeta {s : ℂ} (h0 : s ≠ 0) (hz : riemannZeta s ≠ 0) : Gammaℝ s ≠ 0 := by
  intro hg
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
  rcases n with _ | n
  · exact h0 (by simpa using hn)
  · apply hz
    rw [hn]
    have := riemannZeta_neg_two_mul_nat_add_one n
    convert this using 2; push_cast; ring

lemma riemannZeta_eq_xi {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    riemannZeta z = 2 * xi z / (z * (z - 1)) * (Gammaℝ z)⁻¹ := by
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, xi]
  have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1'' : 1 - z ≠ 0 := fun e => h1' (by linear_combination -e)
  rw [div_eq_mul_inv]
  congr 1
  field_simp
  ring

lemma hasDerivAt_Gammaℝ {s : ℂ} (hg : Gammaℝ s ≠ 0) :
    HasDerivAt Gammaℝ (-(deriv (fun z => (Gammaℝ z)⁻¹) s) / ((Gammaℝ s)⁻¹) ^ 2) s := by
  have hd := (differentiable_Gammaℝ_inv s).hasDerivAt
  exact (hd.inv (inv_ne_zero hg)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)

theorem logDeriv_riemannZeta_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv xi s - 1 / s - 1 / (s - 1) - logDeriv Gammaℝ s := by
  have hg := Gammaℝ_ne_zero_of_zeta h0 hz
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  set f : ℂ → ℂ := fun z => 2 * xi z / (z * (z - 1)) * (Gammaℝ z)⁻¹ with hf
  have hev : riemannZeta =ᶠ[𝓝 s] f := by
    have : ∀ᶠ z in 𝓝 s, z ≠ 0 ∧ z ≠ 1 :=
      (isOpen_ne.eventually_mem h0).and (isOpen_ne.eventually_mem h1)
    filter_upwards [this] with z hz using riemannZeta_eq_xi hz.1 hz.2
  have hxi : xi s ≠ 0 := by
    have := riemannZeta_eq_xi h0 h1
    intro e; rw [e] at this; simp at this; exact hz this
  have hd := (((xi_differentiable s).hasDerivAt.const_mul (2 : ℂ)).div
      (((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)))
      (mul_ne_zero h0 h1')).mul (differentiable_Gammaℝ_inv s).hasDerivAt
  have hd' : HasDerivAt f _ s := hd
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, hd'.deriv, logDeriv_apply, logDeriv_apply,
    (hasDerivAt_Gammaℝ hg).deriv]
  simp only [hf, id, Pi.mul_apply, Pi.div_apply]
  have hgi : (Gammaℝ s)⁻¹ ≠ 0 := inv_ne_zero hg
  field_simp
  ring

/-- **Partial fractions for ζ′/ζ** (Davenport ch. 12 (17)): for s ≠ 0, 1 with ζ(s) ≠ 0,
  ∑_ρ m_ρ (1/(s − ρ) + 1/ρ) = ζ′/ζ(s) + 1/s + 1/(s − 1) + Γℝ′/Γℝ(s) + (1 + γ/2 − ½ log 4π),
absolutely convergent, i.e. ζ′/ζ(s) = B − 1/s − 1/(s−1) − Γℝ′/Γℝ(s) + ∑_ρ m_ρ(1/(s−ρ) + 1/ρ). -/
theorem hasSum_logDeriv_riemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    HasSum (fun ρ : StripZero =>
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℂ) * (1 / (s - ρ.1) + 1 / ρ.1))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s
        + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ)) := by
  have hxi : xi s ≠ 0 := by
    have := riemannZeta_eq_xi h0 h1
    intro e; rw [e] at this; simp at this; exact hz this
  have := hasSum_logDeriv_ξ (s := s) hxi
  rw [logDeriv_riemannZeta_eq h0 h1 hz]
  convert this using 1
  rw [Lagarias.ξ_eq]
  ring

end LeanClassics.ZeroSum
