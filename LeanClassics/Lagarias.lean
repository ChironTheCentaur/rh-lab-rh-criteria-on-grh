/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Lagarias.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Lagarias's positivity criterion (1999): RH holds if and only if Re ξ'/ξ(s) > 0 for every s with
Re s > 1/2 at which ξ(s) ≠ 0, where ξ(s) = s(s − 1)/2 · Λ₀(s) + 1/2 is Riemann's ξ-function
(Mathlib's `completedRiemannZeta₀`; this equals ½ s(s − 1) π^{−s/2} Γ(s/2) ζ(s)).

(⇒) zeta23's identity Re ξ'/ξ(s) = ∑ m_ρ (σ − β)/|s − ρ|² (`Zeta23.XiPrime.re_logDeriv_xi_eq_tsum`)
    has every term positive when all β = 1/2.
(⇐) d/dσ |ξ(σ + iγ)|² = 2 |ξ|² Re ξ'/ξ ≥ 0 on σ > 1/2, so |ξ(σ + iγ)|² is nondecreasing there; a zero
    β + iγ with β > 1/2 would force ξ(σ + iγ) = 0 on all of (1/2, β], infinitely many zeros in a
    bounded window, which is impossible.
-/
import Zeta23.XiPrime.ExplicitFormula.ZeroFree
import LeanClassics.PsiCriterion

open Complex

noncomputable section

namespace LeanClassics.Lagarias

/-- Riemann's ξ-function in Mathlib terms (definitionally zeta23's `Zeta23.XiPrime.xi`). -/
abbrev ξ (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

lemma ξ_eq : ξ = Zeta23.XiPrime.xi := rfl

lemma rh_imp_pos (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hξ : ξ s ≠ 0) :
    0 < (logDeriv ξ s).re := by
  rw [ξ_eq] at hξ ⊢
  rw [Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum hξ]
  have hsum := Zeta23.XiPrime.ZeroFree.summable_re_one_div hξ
  have hpos : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 < (Zeta23.zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    intro ρ
    have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
    have hhalf : (ρ : ℂ).re = 1 / 2 := by
      refine hRH ρ hρ.1 ?_ ?_
      · rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        have := hρ.2.1
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · intro h; have := hρ.2.2; rw [h] at this; simp at this
    have hm : (1 : ℝ) ≤ Zeta23.zeroMult (ρ : ℂ) := by
      exact_mod_cast Zeta23.zetaSeam.one_le_mult ρ hρ
    have hne : s - ρ ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      apply hξ
      rw [h]
      exact (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mpr hρ
    have h1 : 0 < s.re - (ρ : ℂ).re := by linarith
    exact mul_pos (by linarith) (div_pos h1 (Complex.normSq_pos.mpr hne))
  obtain ⟨ρ₀, hρ₀⟩ := Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero
  exact hsum.tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)

lemma pos_imp_rh (h : ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re) :
    RiemannHypothesis := by
  refine LeanClassics.Psi.rh_of_no_zeros fun s₀ hs₀ hs₁ hz => ?_
  rcases le_or_gt 1 s₀.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hnt : Zeta23.IsNontrivialZero s₀ := ⟨hz, by linarith, h1⟩
  set γ : ℝ := s₀.im
  set β : ℝ := s₀.re
  have hdiff : Differentiable ℂ ξ := Zeta23.XiPrime.xi_differentiable
  set p : ℝ → ℂ := fun σ => ξ ((σ : ℂ) + γ * I) with hp
  set g : ℝ → ℝ := fun σ => ‖p σ‖ ^ 2 with hg
  have hpd : ∀ σ : ℝ, HasDerivAt p (deriv ξ ((σ : ℂ) + γ * I)) σ := by
    intro σ
    have h := ((hdiff ((σ : ℂ) + γ * I)).hasDerivAt.comp (σ : ℂ)
      ((hasDerivAt_id (σ : ℂ)).add_const (γ * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  have hgd : ∀ σ : ℝ, HasDerivAt g (2 * inner ℝ (p σ) (deriv ξ ((σ : ℂ) + γ * I))) σ :=
    fun σ => (hpd σ).norm_sq
  have hgnn : ∀ σ : ℝ, 1 / 2 < σ → 0 ≤ 2 * inner ℝ (p σ) (deriv ξ ((σ : ℂ) + γ * I)) := by
    intro σ hσ
    rw [Complex.inner]
    by_cases h0 : p σ = 0
    · rw [h0]; simp
    have hl := h ((σ : ℂ) + γ * I) (by simpa using hσ) h0
    set z : ℂ := (σ : ℂ) + γ * I with hz
    set ℓ : ℂ := logDeriv ξ z with hℓ
    have hpz : p σ = ξ z := rfl
    have hd : deriv ξ z = p σ * ℓ := by
      have hne : ξ z ≠ 0 := hpz ▸ h0
      rw [hℓ, logDeriv_apply, hpz]
      calc deriv ξ z = ξ z * deriv ξ z / ξ z := (mul_div_cancel_left₀ _ hne).symm
        _ = ξ z * (deriv ξ z / ξ z) := mul_div_assoc _ _ _
    rw [hd]
    have e : (p σ * ℓ * (starRingEnd ℂ) (p σ)).re = Complex.normSq (p σ) * ℓ.re := by
      rw [mul_comm (p σ) ℓ, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, mul_comm]
    rw [e]
    have := Complex.normSq_nonneg (p σ)
    positivity
  -- g is monotone on (1/2, ∞)
  have hmono : MonotoneOn g (Set.Ioi (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
    · exact fun σ _ => (hgd σ).continuousAt.continuousWithinAt
    · exact fun σ _ => (hgd σ).differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [interior_Ioi] at hσ
      rw [(hgd σ).deriv]
      exact hgnn σ hσ
  have hβ0 : g β = 0 := by
    simp only [hg, hp]
    have : ((β : ℂ) + γ * I) = s₀ := Complex.re_add_im s₀
    rw [this]
    have : ξ s₀ = 0 := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s₀).mpr hnt
    simp [this]
  -- every point of (1/2, β] is a zero
  have hzeros : ∀ σ ∈ Set.Ioc (1 / 2 : ℝ) β, (σ : ℂ) + γ * I ∈ Zeta23.zerosIn (γ - 1) γ := by
    intro σ hσ
    have hle : g σ ≤ g β := hmono hσ.1 (show β ∈ Set.Ioi (1 / 2 : ℝ) from hs₀) hσ.2
    rw [hβ0] at hle
    have hg0 : g σ = 0 := le_antisymm hle (by simp only [hg]; positivity)
    have hp0 : ξ ((σ : ℂ) + γ * I) = 0 := by
      simp only [hg, hp] at hg0; simpa using hg0
    have hnt' := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mp hp0
    refine ⟨hnt', ?_, ?_⟩ <;> simp
  have hinj : Set.InjOn (fun σ : ℝ => (σ : ℂ) + γ * I) (Set.Ioc (1 / 2 : ℝ) β) := by
    intro a _ b _ hab
    have := congrArg Complex.re hab
    simpa using this
  have hinf := (Set.Ioc_infinite hs₀).image hinj
  exact hinf ((Zeta23.zerosIn_finite (γ - 1) γ).subset (by
    rintro _ ⟨σ, hσ, rfl⟩; exact hzeros σ hσ))

/-- **Lagarias's criterion.** RH holds iff Re ξ'/ξ(s) > 0 at every s with Re s > 1/2 and ξ(s) ≠ 0. -/
theorem riemannHypothesis_iff_re_logDeriv_xi_pos :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re :=
  ⟨fun hRH _ hs hξ => rh_imp_pos hRH hs hξ, pos_imp_rh⟩

end LeanClassics.Lagarias
