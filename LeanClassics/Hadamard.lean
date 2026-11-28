/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Hadamard.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Hadamard's partial-fraction expansion of ξ′/ξ (Davenport, Multiplicative Number Theory, ch. 12, (8)):
for every s with ξ(s) ≠ 0,

  ξ′(s)/ξ(s) = B + ∑_ρ m_ρ (1/(s − ρ) + 1/ρ),   B = −(1 + γ/2 − ½ log 4π),

the sum running over the distinct nontrivial zeros ρ of ζ with multiplicity m_ρ, absolutely convergent.
Here ξ s = s(s−1)/2·Λ₀(s) + 1/2 (`LeanClassics.Lagarias.ξ`).

Proof: G(s) = ∑ m_ρ(1/(s−ρ) + 1/ρ) converges locally uniformly off the zeros, hence is holomorphic on
U = {ξ ≠ 0}, which is connected (complement of a countable set). zeta23 gives
Re ξ′/ξ(s) = ∑ m_ρ Re 1/(s−ρ), and ∑ m_ρ Re(1/ρ) = 1 + γ/2 − ½ log 4π (`hasSum_re_inv_zeros`), so
f = ξ′/ξ − G + (1 + γ/2 − ½ log 4π) has real part 0 on U. By the open mapping theorem f is constant,
and f(0) = 0 since ξ′/ξ(0) = −ξ′/ξ(1) = −Λ₀(1) and G(0) = 0.
-/
import LeanClassics.ZeroSumConstant

open Complex Filter Topology

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- The Hadamard term m_ρ (1/(s − ρ) + 1/ρ). -/
def hterm (s : ℂ) (ρ : C) : ℂ := (zeroMult (ρ : ℂ) : ℂ) * (1 / (s - ρ) + 1 / (ρ : ℂ))

lemma carrier_countable : (C : Set ℂ).Countable := by
  have : (C : Set ℂ) ⊆ ⋃ k : ℤ, zetaZeroConfig.carrier ∩ {ρ | (k : ℝ) < ρ.im ∧ ρ.im ≤ k + 1} := by
    intro ρ hρ
    refine Set.mem_iUnion.mpr ⟨⌈ρ.im⌉ - 1, hρ, ?_, ?_⟩
    · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
    · push_cast; linarith [Int.le_ceil ρ.im]
  exact (Set.countable_iUnion fun k : ℤ =>
    (zetaZeroConfig.finite_window (k : ℝ) ((k : ℝ) + 1)).countable).mono this

lemma xi_ne_zero_iff_not_mem (s : ℂ) : xi s ≠ 0 ↔ s ∉ (C : Set ℂ) := by
  rw [Ne, xi_eq_zero_iff]; rfl

/-- Uniform bound near a point off the zeros. -/
lemma local_bound {s₀ : ℂ} (h₀ : xi s₀ ≠ 0) : ∃ r > 0, ∃ u : C → ℝ, Summable u ∧
    ∀ ρ : C, ∀ s ∈ Metric.ball s₀ r, s ≠ ρ ∧ ‖hterm s ρ‖ ≤ u ρ := by
  obtain ⟨c₀, hc₀, h0⟩ := exists_normSq_sub_ge h₀
  have hxi0 : xi 0 ≠ 0 := by simp [xi]
  obtain ⟨c₁, hc₁, h1⟩ := exists_normSq_sub_ge hxi0
  set r : ℝ := min 1 (Real.sqrt c₀ / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  set K : ℝ := 2 * (‖s₀‖ + 1) / Real.sqrt (c₀ * c₁) with hK
  have hS := (Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left K
  refine ⟨r, hr0, fun ρ => K * ((zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))), hS,
    fun ρ s hs => ?_⟩
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ) with hN
  have hN1 : 1 ≤ N := by have := Complex.normSq_nonneg (gammaOf ρ); linarith
  have hA : c₀ * N ≤ ‖s₀ - ρ‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact h0 ρ hρ
  have hB : c₁ * N ≤ ‖(ρ : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; have := h1 ρ hρ; simpa using this
  have hsr : ‖s - s₀‖ < r := by rw [← dist_eq_norm]; exact hs
  -- |s₀ − ρ| ≥ √c₀ ≥ 2r
  have hd0 : Real.sqrt c₀ ≤ ‖s₀ - ρ‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _)] ; nlinarith
  have h2r : 2 * r ≤ Real.sqrt c₀ := by
    have := min_le_right 1 (Real.sqrt c₀ / 2); rw [← hr] at this; linarith
  have hsρ : ‖s₀ - ρ‖ / 2 ≤ ‖s - ρ‖ := by
    have := norm_sub_norm_le (s₀ - ρ) (s₀ - s)
    have e : s₀ - ρ - (s₀ - s) = s - ρ := by ring
    rw [e] at this
    have : ‖s₀ - s‖ = ‖s - s₀‖ := norm_sub_rev _ _
    linarith
  have hspos : 0 < ‖s - ρ‖ := by
    have : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
    linarith
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by
    have : 0 < c₁ * N := by positivity
    have : 0 < ‖(ρ : ℂ)‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
  refine ⟨fun h => by rw [h, sub_self, norm_zero] at hspos; exact lt_irrefl _ hspos, ?_⟩
  -- ‖1/(s−ρ) + 1/ρ‖ = ‖s‖/(‖s−ρ‖‖ρ‖)
  have hsne : s - ρ ≠ 0 := norm_pos_iff.mp hspos
  have hρne : (ρ : ℂ) ≠ 0 := norm_pos_iff.mp hρpos
  have heq : 1 / (s - ρ) + 1 / (ρ : ℂ) = s / ((s - ρ) * ρ) := by field_simp; ring
  have hs_le : ‖s‖ ≤ ‖s₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' s s₀
    have : r ≤ 1 := min_le_left _ _
    rw [norm_sub_rev] at *; linarith [norm_sub_rev s s₀]
  have hprod : Real.sqrt (c₀ * c₁) * N ≤ ‖s₀ - ρ‖ * ‖(ρ : ℂ)‖ := by
    have h := mul_le_mul hA hB (by positivity) (by positivity)
    rw [← mul_pow] at h
    have : (Real.sqrt (c₀ * c₁) * N) ^ 2 = c₀ * N * (c₁ * N) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← this] at h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h
  unfold hterm
  rw [heq, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
  have hm0 : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
  have hsq : 0 < Real.sqrt (c₀ * c₁) := Real.sqrt_pos.mpr (by positivity)
  have hd0pos : 0 < ‖s₀ - ρ‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hc₀) hd0
  calc (zeroMult (ρ : ℂ) : ℝ) * (‖s‖ / (‖s - ρ‖ * ‖(ρ : ℂ)‖))
      ≤ (zeroMult (ρ : ℂ) : ℝ) * ((‖s₀‖ + 1) / (‖s₀ - ρ‖ / 2 * ‖(ρ : ℂ)‖)) := by
        gcongr
    _ = (zeroMult (ρ : ℂ) : ℝ) * (2 * (‖s₀‖ + 1) / (‖s₀ - ρ‖ * ‖(ρ : ℂ)‖)) := by
        congr 1; field_simp
    _ ≤ (zeroMult (ρ : ℂ) : ℝ) * (2 * (‖s₀‖ + 1) / (Real.sqrt (c₀ * c₁) * N)) := by
        gcongr
    _ = K * ((zeroMult (ρ : ℂ) : ℝ) / N) := by
        rw [hK]; field_simp

/-- Davenport's constant 1 + γ/2 − ½ log 4π. -/
def dav : ℝ := 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2

lemma completedRiemannZeta₀_one_eq : completedRiemannZeta₀ 1 = (dav : ℂ) := by
  rw [completedRiemannZeta₀_one, dav]
  have : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  rw [this]; push_cast; ring

lemma logDeriv_xi_zero : logDeriv xi 0 = -(dav : ℂ) := by
  have := logDeriv_xi_one_sub 1
  rw [sub_self, logDeriv_xi_one, completedRiemannZeta₀_one_eq] at this
  exact this

lemma summable_hterm {s : ℂ} (h : xi s ≠ 0) : Summable (hterm s) := by
  obtain ⟨r, hr, u, hu, hb⟩ := local_bound h
  exact hu.of_norm_bounded (fun ρ => (hb ρ s (Metric.mem_ball_self hr)).2)

/-- The Hadamard sum G(s) = ∑ m_ρ (1/(s − ρ) + 1/ρ). -/
def G (s : ℂ) : ℂ := ∑' ρ : C, hterm s ρ

lemma isOpen_U : IsOpen {s : ℂ | xi s ≠ 0} :=
  isOpen_ne_fun xi_differentiable.continuous continuous_const

lemma differentiableOn_G : DifferentiableOn ℂ G {s : ℂ | xi s ≠ 0} := by
  intro s₀ h₀
  obtain ⟨r, hr, u, hu, hb⟩ := local_bound h₀
  have hd : DifferentiableOn ℂ G (Metric.ball s₀ r) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun ρ => ?_) Metric.isOpen_ball
      (fun ρ w hw => (hb ρ w hw).2)
    intro w hw
    have hne : w - ρ ≠ 0 := sub_ne_zero.mpr (hb ρ w hw).1
    have hi : DifferentiableAt ℂ (fun w : ℂ => (w - ρ)⁻¹) w := DifferentiableAt.inv (by fun_prop) hne
    have : DifferentiableAt ℂ (fun w : ℂ => hterm w ρ) w := by
      unfold hterm; simp only [one_div]; fun_prop
    exact this.differentiableWithinAt
  exact (hd s₀ (Metric.mem_ball_self hr)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hr))

lemma re_G {s : ℂ} (h : xi s ≠ 0) : (G s).re = (logDeriv xi s).re + dav := by
  have h1 : HasSum (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * ((1 : ℂ) / (s - ρ)).re)
      (logDeriv xi s).re := by
    rw [re_logDeriv_xi_eq_tsum h]
    convert (summable_re_one_div h).hasSum using 1
    funext ρ; congr 1; rw [one_div, Complex.inv_re]; simp
  have h2 : HasSum (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * ((1 : ℂ) / ρ).re) dav :=
    hasSum_re_inv_zeros
  have h3 := Complex.hasSum_re (summable_hterm h).hasSum
  refine h3.unique ?_
  convert h1.add h2 using 1
  funext ρ
  simp [hterm, Complex.mul_re, mul_add]

lemma G_zero : G 0 = 0 := by
  have : ∀ ρ : C, hterm 0 ρ = 0 := fun ρ => by unfold hterm; ring
  simp only [G, this, tsum_zero]

lemma differentiableOn_logDeriv_xi : DifferentiableOn ℂ (logDeriv xi) {s : ℂ | xi s ≠ 0} := by
  have hd : DifferentiableOn ℂ (deriv xi) Set.univ :=
    xi_differentiable.differentiableOn.deriv isOpen_univ
  intro s hs
  have : logDeriv xi = fun s => deriv xi s / xi s := rfl
  rw [this]
  exact ((hd s trivial).differentiableAt Filter.univ_mem).differentiableWithinAt.div
    xi_differentiable.differentiableAt.differentiableWithinAt hs

lemma isConnected_U : IsConnected {s : ℂ | xi s ≠ 0} := by
  have : {s : ℂ | xi s ≠ 0} = (C : Set ℂ)ᶜ := by
    ext s; exact xi_ne_zero_iff_not_mem s
  rw [this]
  exact carrier_countable.isConnected_compl_of_one_lt_rank (by simp)

/-- ξ′/ξ(s) + (1 + γ/2 − ½ log 4π) = G(s) off the zeros. -/
lemma logDeriv_xi_add_dav {s : ℂ} (h : xi s ≠ 0) : logDeriv xi s + dav = G s := by
  set U := {s : ℂ | xi s ≠ 0}
  set f : ℂ → ℂ := fun s => logDeriv xi s - G s + dav with hf
  have hfa : AnalyticOnNhd ℂ f U :=
    ((differentiableOn_logDeriv_xi.sub differentiableOn_G).add_const _).analyticOnNhd isOpen_U
  have hre : ∀ z ∈ U, (f z).re = 0 := fun z hz => by
    simp only [hf, Complex.add_re, Complex.sub_re, re_G hz, Complex.ofReal_re]; ring
  have h0U : (0 : ℂ) ∈ U := by show xi 0 ≠ 0; simp [xi]
  have hf0 : f 0 = 0 := by simp only [hf, logDeriv_xi_zero, G_zero]; ring
  rcases hfa.is_constant_or_isOpen isConnected_U.isPreconnected with ⟨w, hw⟩ | hopen
  · have := hw s h
    rw [← hw 0 h0U, hf0] at this
    have e : logDeriv xi s - G s + dav = 0 := this
    linear_combination e
  · exfalso
    have ho := hopen U le_rfl isOpen_U
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (f 0) ⟨0, h0U, rfl⟩
    have hm : f 0 + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (f 0) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    obtain ⟨z, hz, hfz⟩ := hball hm
    have := congrArg Complex.re hfz
    rw [hre z hz, Complex.add_re, hf0, Complex.zero_re, Complex.ofReal_re] at this
    linarith

/-- **Hadamard's partial fractions for ξ′/ξ** (Davenport ch. 12 (8)): for every s with ξ(s) ≠ 0,
  ∑_ρ m_ρ (1/(s − ρ) + 1/ρ) = ξ′(s)/ξ(s) + (1 + γ/2 − ½ log 4π),
absolutely convergent, over the distinct zeros ρ of ζ in the open critical strip with their
multiplicities. Equivalently ξ′/ξ(s) = B + ∑_ρ m_ρ(1/(s − ρ) + 1/ρ) with B = −(1 + γ/2 − ½ log 4π). -/
theorem hasSum_logDeriv_ξ {s : ℂ} (h : Lagarias.ξ s ≠ 0) :
    HasSum (fun ρ : StripZero =>
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℂ) * (1 / (s - ρ.1) + 1 / ρ.1))
      (logDeriv Lagarias.ξ s
        + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ)) := by
  have hs := (summable_hterm h).hasSum
  rw [show (∑' ρ : C, hterm s ρ) = G s from rfl, ← logDeriv_xi_add_dav h] at hs
  exact hs

/-- Absolute convergence of the Hadamard sum off the zeros. -/
theorem summable_norm_hadamard {s : ℂ} (h : Lagarias.ξ s ≠ 0) :
    Summable (fun ρ : StripZero =>
        ‖((analyticOrderAt riemannZeta ρ.1).toNat : ℂ) * (1 / (s - ρ.1) + 1 / ρ.1)‖) := by
  obtain ⟨r, hr, u, hu, hb⟩ := local_bound h
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => (hb ρ s (Metric.mem_ball_self hr)).2)

end LeanClassics.ZeroSum
