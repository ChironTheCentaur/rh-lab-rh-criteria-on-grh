/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Lindelof.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Lindelöf (1908), the convexity bound: for 0 ≤ σ ≤ 1 and |t| ≥ 3,

  |ζ(σ + it)| ≤ C · |t|^{(1−σ)/2} · log|t|,     in particular |ζ(1/2 + it)| ≪ |t|^{1/4} log|t|.

Proof: on Re s = 1, |ζ(1+it)| ≪ log|t| (PNT+ `ZetaUpperBnd`, vendored in zeta23). On Re s = 0 the
functional equation and |Γ(1−it)|² = πt/sinh(πt) give |ζ(it)| ≤ |t|^{1/2} |ζ(1−it)|. Phragmén–Lindelöf
(Mathlib `PhragmenLindelof.vertical_strip`) is applied, for each t₀, to
  h(s) = (s−1)ζ(s) · exp((s − it₀)²) · (1+|t₀|)^{−(3−s)/2} / log(|t₀|+3),
whose Gaussian factor localises at height t₀; a crude bound |ζ(s)| ≪ |t| e^{2|t|} in the strip
(PNT+'s Euler–Maclaurin formula for Re s ≥ 1/2, the functional equation below) supplies the growth
hypothesis.
-/
import LeanClassics.Lagarias
import Zeta23.FromPNTPlus.ZetaBounds

open Complex Real Set Filter

noncomputable section

namespace LeanClassics.Lindelof

/-! ### Γ on vertical lines -/

lemma Gamma_one_sub_mul_conj {t : ℝ} (ht : t ≠ 0) :
    Complex.Gamma (1 - t * I) * (starRingEnd ℂ) (Complex.Gamma (1 - t * I))
      = ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
  have htI : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero
  have hc : (starRingEnd ℂ) (1 - t * I) = t * I + 1 := by
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [← Complex.Gamma_conj, hc, Complex.Gamma_add_one _ htI]
  have hr := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I)
  have hs : Complex.sin (Real.pi * ((t : ℂ) * I)) = ((Real.sinh (Real.pi * t) : ℝ) : ℂ) * I := by
    rw [← mul_assoc, show (Real.pi : ℂ) * t = ((Real.pi * t : ℝ) : ℂ) by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero ht
  rw [hs] at hr
  have hsh' : ((Real.sinh (Real.pi * t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsh
  calc Complex.Gamma (1 - t * I) * (t * I * Complex.Gamma (t * I))
      = t * I * (Complex.Gamma (t * I) * Complex.Gamma (1 - t * I)) := by ring
    _ = t * I * (Real.pi / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * I)) := by rw [hr]
    _ = ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
        push_cast; field_simp

lemma norm_Gamma_one_sub_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - t * I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  have h := Gamma_one_sub_mul_conj ht
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma norm_cos_one_sub {t : ℝ} :
    ‖Complex.cos (Real.pi * (1 - t * I) / 2)‖ = |Real.sinh (Real.pi * t / 2)| := by
  have : Real.pi * (1 - t * I) / 2 = (Real.pi / 2 : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.cos_pi_div_two_sub, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- On the line Re s = 0: |ζ(it)| ≤ |t|^{1/2} |ζ(1 − it)|. -/
lemma norm_zeta_I_le {t : ℝ} (ht : t ≠ 0) :
    ‖riemannZeta (t * I)‖ ≤ Real.sqrt |t| * ‖riemannZeta (1 - t * I)‖ := by
  have hn : ∀ n : ℕ, (1 : ℂ) - t * I ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [n.cast_nonneg (α := ℝ)]
  have h1 : (1 : ℂ) - t * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht this
  have hfe := riemannZeta_one_sub hn h1
  rw [show (1 : ℂ) - (1 - t * I) = t * I by ring] at hfe
  have hpow : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - t * I))‖ = (2 * Real.pi)⁻¹ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [Real.rpow_neg_one]
  rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, hpow, norm_cos_one_sub]
  set X : ℝ := ‖Complex.Gamma (1 - t * I)‖ * |Real.sinh (Real.pi * t / 2)| with hX
  have hX0 : 0 ≤ X := by positivity
  set y : ℝ := Real.pi * t / 2 with hy
  have hsinh2 : Real.sinh (Real.pi * t) = 2 * Real.sinh y * Real.cosh y := by
    rw [← Real.sinh_two_mul]; congr 1; rw [hy]; ring
  have hcosh : 0 < Real.cosh y := Real.cosh_pos y
  have hty : t * Real.sinh y ≤ |t| * Real.cosh y := by
    have hsl : |Real.sinh y| ≤ Real.cosh y := by
      have := Real.cosh_sq y
      rw [abs_le]; constructor <;> nlinarith [Real.cosh_pos y]
    calc t * Real.sinh y ≤ |t * Real.sinh y| := le_abs_self _
      _ = |t| * |Real.sinh y| := abs_mul _ _
      _ ≤ |t| * Real.cosh y := by gcongr
  have hsy : Real.sinh y ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero, hy]; exact div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) two_ne_zero
  have hX2 : X ^ 2 ≤ Real.pi ^ 2 * |t| := by
    have hG := norm_Gamma_one_sub_sq ht
    have : X ^ 2 = Real.pi * (t * Real.sinh y) / (2 * Real.cosh y) := by
      rw [hX, mul_pow, sq_abs, hG, hsinh2]
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h0 : 0 ≤ |t| * Real.cosh y := by positivity
    have h3 : Real.pi * (t * Real.sinh y) ≤ Real.pi * (|t| * Real.cosh y) :=
      mul_le_mul_of_nonneg_left hty Real.pi_pos.le
    have h4 : 0 ≤ (Real.pi ^ 2 * 2 - Real.pi) * (|t| * Real.cosh y) :=
      mul_nonneg (by nlinarith) h0
    nlinarith
  have hXle : X ≤ Real.pi * Real.sqrt |t| := by
    rw [← Real.sqrt_sq hX0, ← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hX2
  have hz : 0 ≤ ‖riemannZeta (1 - t * I)‖ := norm_nonneg _
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  calc 2 * (2 * Real.pi)⁻¹ * ‖Complex.Gamma (1 - t * I)‖ * |Real.sinh (Real.pi * t / 2)|
        * ‖riemannZeta (1 - t * I)‖
      = X / Real.pi * ‖riemannZeta (1 - t * I)‖ := by
        rw [hX, hy]; field_simp
    _ ≤ Real.sqrt |t| * ‖riemannZeta (1 - t * I)‖ := by
        gcongr
        rw [div_le_iff₀ Real.pi_pos]; linarith

/-! ### A crude bound in the strip -/

lemma norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma Gamma_le_inv {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) : Real.Gamma σ ≤ 1 / σ := by
  have hadd := Real.Gamma_add_one h0.ne'
  have hle : Real.Gamma (σ + 1) ≤ 1 := by
    have hseg : σ + 1 ∈ segment ℝ (1 : ℝ) 2 := by
      rw [segment_eq_Icc (by norm_num)]; constructor <;> linarith
    have := Real.convexOn_Gamma.le_on_segment (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (by norm_num : (2 : ℝ) ∈ Ioi 0) hseg
    have h2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
    rw [Real.Gamma_one, h2, max_self] at this
    exact this
  rw [le_div_iff₀ h0, mul_comm, ← hadd]
  exact hle

lemma norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  rw [norm_div, Complex.norm_two]
  calc ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2
      ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ Real.exp |z.im| := by
        have := Real.exp_le_exp.mpr (neg_le_abs z.im)
        have := Real.exp_le_exp.mpr (le_abs_self z.im)
        linarith

/-- For 1/2 ≤ Re s ≤ 1 and |Im s| ≥ 2: |ζ(s)| ≤ 2 + 4|Im s| (PNT+'s Euler–Maclaurin formula, N = 1). -/
lemma norm_zeta_le_right {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re ≤ 1) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 4 * |s.im| := by
  set σ := s.re with hσ
  set t := s.im with ht'
  have hs : s = σ + t * I := (Complex.re_add_im s).symm
  have hσ0 : 0 < σ := by linarith
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hs1 : s ≠ 1 := by intro h; apply ht0; rw [ht', h]; simp
  have hs0 : s ≠ 0 := by intro h; apply ht0; rw [ht', h]; simp
  rw [← Zeta0EqZeta (N := 1) one_pos (by rw [← hσ]; exact hσ0) hs1, riemannZeta0_apply]
  have hD := ZetaBnd_aux1 1 le_rfl ⟨hσ0, by linarith⟩ ht
  simp only [div_cpow_eq_cpow_neg, Nat.cast_one, Real.one_rpow, mul_one] at hD
  rw [← hs] at hD
  have hA : ∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  have h1s : ‖(1 : ℂ) - s‖ ≥ 2 := by
    calc ‖(1 : ℂ) - s‖ ≥ |((1 : ℂ) - s).im| := Complex.abs_im_le_norm _
      _ = |t| := by simp [ht']
      _ ≥ 2 := ht
  have hB : ‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ ≤ 1 / 2 := by
    rw [Nat.cast_one, Complex.one_cpow, norm_div, norm_neg, norm_one]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hC : ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ = 1 / 2 := by
    rw [Nat.cast_one, Complex.one_cpow]; simp
  rw [hA]
  calc ‖1 + (-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) + -((1 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))‖
      ≤ ‖(1 : ℂ)‖ + (‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ + ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ +
        ‖s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ 1 + (1 / 2 + 1 / 2 + 2 * |t| / σ) := by
        rw [norm_one, hC]
        gcongr
        simpa using hD
    _ ≤ 2 + 4 * |s.im| := by
        rw [← ht']
        have : 2 * |t| / σ ≤ 4 * |t| := by
          rw [div_le_iff₀ hσ0]; nlinarith [abs_nonneg t]
        linarith

/-- Crude bound in the closed strip: |ζ(s)| ≤ 4(2 + 4|t|)e^{2|t|} for 0 ≤ Re s ≤ 1, |t| ≥ 2. -/
lemma norm_zeta_le_strip {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (2 + 4 * |s.im|) * Real.exp (2 * |s.im|) := by
  have hpos : 0 ≤ 2 + 4 * |s.im| := by positivity
  have hexp1 : 1 ≤ Real.exp (2 * |s.im|) := Real.one_le_exp (by positivity)
  rcases le_or_gt (1 / 2) s.re with hh | hh
  · have := norm_zeta_le_right hh h1 ht
    nlinarith
  set w : ℂ := 1 - s with hw
  have hwre : w.re = 1 - s.re := by simp [hw]
  have hwim : w.im = -s.im := by simp [hw]
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [n.cast_nonneg (α := ℝ)]
  have hw1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hwim] at this; simp at this
    rw [this] at ht; norm_num at ht
  have hfe := riemannZeta_one_sub hwn hw1
  rw [show 1 - w = s by simp [hw]] at hfe
  have hζw : ‖riemannZeta w‖ ≤ 2 + 4 * |s.im| := by
    have := norm_zeta_le_right (s := w) (by rw [hwre]; linarith) (by rw [hwre]; linarith)
      (by rw [hwim, abs_neg]; exact ht)
    rwa [hwim, abs_neg] at this
  have hpow : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp [hwre]; linarith
  have hΓ : ‖Complex.Gamma w‖ ≤ 2 := by
    refine (norm_Gamma_le_Gamma_re (by rw [hwre]; linarith)).trans ?_
    rw [hwre]
    refine (Gamma_le_inv (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (2 * |s.im|) := by
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    have : (↑Real.pi * w / 2).im = Real.pi * w.im / 2 := by simp
    rw [this, hwim, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_two]
    have := abs_nonneg s.im
    nlinarith [Real.pi_lt_four]
  rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two]
  calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖
        * ‖riemannZeta w‖
      ≤ 2 * 1 * 2 * Real.exp (2 * |s.im|) * (2 + 4 * |s.im|) := by gcongr
    _ = 4 * (2 + 4 * |s.im|) * Real.exp (2 * |s.im|) := by ring

/-! ### F(s) = (s − 1)ζ(s) on the two boundary lines -/

/-- The entire function F(s) = (s − 1)ζ(s) (Mathlib's `riemannZeta₁`). -/
abbrev F : ℂ → ℂ := riemannZeta₁

lemma F_eq {s : ℂ} (hs : s ≠ 1) : F s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

lemma F_continuous : Continuous F := differentiable_riemannZeta₁.continuous

lemma log_ge_one {t : ℝ} : 1 ≤ Real.log (|t| + 3) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

/-- Bounds on the lines Re s = 1 and Re s = 0. -/
lemma F_line_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
    ‖F (1 + t * I)‖ ≤ K * (1 + |t|) ^ (1 : ℝ) * Real.log (|t| + 3) ∧
    ‖F (t * I)‖ ≤ K * (1 + |t|) ^ (3 / 2 : ℝ) * Real.log (|t| + 3) := by
  obtain ⟨A, hA, C, hC, hbnd⟩ := ZetaUpperBnd
  have hcpt : IsCompact (Set.Icc (-3 : ℝ) 3) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := hcpt.exists_bound_of_continuousOn
    (f := fun t : ℝ => F (1 + t * I)) (F_continuous.comp (by fun_prop)).continuousOn
  obtain ⟨M0, hM0⟩ := hcpt.exists_bound_of_continuousOn
    (f := fun t : ℝ => F (t * I)) (F_continuous.comp (by fun_prop)).continuousOn
  refine ⟨max (max M1 M0) C, by positivity, fun t => ?_⟩
  have hl := log_ge_one (t := t)
  have h1t : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hp1 : 1 ≤ (1 + |t|) ^ (1 : ℝ) := Real.one_le_rpow h1t (by norm_num)
  have hp3 : 1 ≤ (1 + |t|) ^ (3 / 2 : ℝ) := Real.one_le_rpow h1t (by norm_num)
  have hK0 : 0 ≤ max (max M1 M0) C := by positivity
  rcases le_or_gt |t| 3 with ht | ht
  · have hmem : t ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp ht
    have h1 := hM1 t hmem
    have h0 := hM0 t hmem
    constructor
    · calc ‖F (1 + t * I)‖ ≤ max (max M1 M0) C := h1.trans (by simp)
        _ = max (max M1 M0) C * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    · calc ‖F (t * I)‖ ≤ max (max M1 M0) C := h0.trans (by simp)
        _ = max (max M1 M0) C * 1 * 1 := by ring
        _ ≤ _ := by gcongr
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hlogt : Real.log |t| ≤ Real.log (|t| + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
  have hCK : C ≤ max (max M1 M0) C := le_max_right _ _
  constructor
  · have hne : (1 : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; exact ht0 this
    rw [F_eq hne, norm_mul, show (1 : ℂ) + t * I - 1 = t * I by ring, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
    have hz := hbnd 1 t ht ⟨by
      have : 0 < A / Real.log |t| := div_pos hA.1 (Real.log_pos (by linarith))
      linarith, by norm_num⟩
    push_cast at hz
    calc |t| * ‖riemannZeta (1 + t * I)‖ ≤ (1 + |t|) * (C * Real.log |t|) := by
          gcongr; linarith
      _ ≤ max (max M1 M0) C * (1 + |t|) * Real.log (|t| + 3) := by
          have : 0 ≤ 1 + |t| := by positivity
          calc (1 + |t|) * (C * Real.log |t|) = C * (1 + |t|) * Real.log |t| := by ring
            _ ≤ max (max M1 M0) C * (1 + |t|) * Real.log (|t| + 3) := by gcongr
  · have hne : (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [F_eq hne, norm_mul]
    have hz := norm_zeta_I_le ht0
    have hz' : ‖riemannZeta (1 - t * I)‖ ≤ C * Real.log |t| := by
      have := hbnd 1 (-t) (by rwa [abs_neg]) ⟨by
        have : 0 < A / Real.log |-t| := div_pos hA.1 (Real.log_pos (by rw [abs_neg]; linarith))
        linarith, by norm_num⟩
      push_cast at this
      rw [abs_neg] at this
      simpa [sub_eq_add_neg] using this
    have hn1 : ‖(t : ℂ) * I - 1‖ ≤ 1 + |t| := by
      refine (norm_sub_le _ _).trans ?_
      simp [Complex.norm_real]; linarith
    have hsq : Real.sqrt |t| ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
    have hsplit : (1 + |t|) ^ (3 / 2 : ℝ) = (1 + |t|) * (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [hsplit]
    calc ‖(t : ℂ) * I - 1‖ * ‖riemannZeta (t * I)‖
        ≤ (1 + |t|) * (Real.sqrt |t| * (C * Real.log |t|)) := by
          gcongr
          exact hz.trans (by gcongr)
      _ ≤ (1 + |t|) * ((1 + |t|) ^ (1 / 2 : ℝ) * (max (max M1 M0) C * Real.log (|t| + 3))) := by
          gcongr
      _ = _ := by ring

/-! ### The Phragmén–Lindelöf step -/

/-- The localised, weighted function h_{t₀}(s) = F(s)·e^{(s − it₀)²}·(1+|t₀|)^{−(3−s)/2}. -/
def h (t₀ : ℝ) (s : ℂ) : ℂ :=
  F s * Complex.exp ((s - t₀ * I) ^ 2) *
    Complex.exp (-((3 - s) / 2) * (Real.log (1 + |t₀|) : ℂ))

lemma h_differentiable (t₀ : ℝ) : Differentiable ℂ (h t₀) := by
  unfold h
  exact (differentiable_riemannZeta₁.mul (by fun_prop)).mul (by fun_prop)

lemma norm_h (t₀ : ℝ) (s : ℂ) :
    ‖h t₀ s‖ = ‖F s‖ * Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) *
      (1 + |t₀|) ^ (-((3 - s.re) / 2)) := by
  unfold h
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  congr 2
  · simp [sq, Complex.mul_re]
  · rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.div_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_im, Complex.div_im, Complex.sub_im, mul_zero, sub_zero]
    norm_num
    ring

lemma bound_aux {u : ℝ} : (1 + |u|) ^ 3 * Real.exp (-u ^ 2) ≤ Real.exp (9 / 4) := by
  have h1 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have h3 : (1 + |u|) ^ 3 ≤ Real.exp (3 * |u|) := by
    calc (1 + |u|) ^ 3 ≤ Real.exp |u| ^ 3 := by gcongr
      _ = Real.exp (3 * |u|) := by rw [← Real.exp_nat_mul]; norm_num
  calc (1 + |u|) ^ 3 * Real.exp (-u ^ 2) ≤ Real.exp (3 * |u|) * Real.exp (-u ^ 2) := by gcongr
    _ = Real.exp (3 * |u| - u ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (9 / 4) := by
        apply Real.exp_le_exp.mpr
        have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        nlinarith [sq_nonneg (|u| - 3 / 2)]

/-- A bound on a boundary line transfers to h_{t₀}, uniformly in t₀ up to log(|t₀|+3). -/
lemma h_line_bound {σ K t₀ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hK : 0 ≤ K)
    (hF : ‖F (σ + t * I)‖ ≤ K * (1 + |t|) ^ ((3 - σ) / 2) * Real.log (|t| + 3)) :
    ‖h t₀ (σ + t * I)‖ ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) := by
  rw [norm_h]
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  rw [hre, him]
  set e : ℝ := (3 - σ) / 2 with he
  set a : ℝ := 1 + |t₀| with ha
  set b : ℝ := 1 + |t - t₀| with hb
  set ℓ : ℝ := Real.log (|t₀| + 3) with hℓ
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have he0 : 0 ≤ e := by rw [he]; linarith
  have he2 : e ≤ 2 := by rw [he]; linarith
  have hℓ1 : 1 ≤ ℓ := log_ge_one
  have hab : 1 + |t| ≤ a * b := by
    have : |t| ≤ |t₀| + |t - t₀| := by
      calc |t| = |t₀ + (t - t₀)| := by ring_nf
        _ ≤ |t₀| + |t - t₀| := abs_add_le _ _
    rw [ha, hb]; nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]
  have hpow : (1 + |t|) ^ e ≤ a ^ e * b ^ e := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hab he0
  have hbe : b ^ e ≤ b ^ 2 := by
    calc b ^ e ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 he2
      _ = b ^ 2 := Real.rpow_two b
  have hlog : Real.log (|t| + 3) ≤ ℓ * b := by
    have h1 : |t| + 3 ≤ (|t₀| + 3) * b := by
      have : |t| ≤ |t₀| + |t - t₀| := by
        calc |t| = |t₀ + (t - t₀)| := by ring_nf
          _ ≤ |t₀| + |t - t₀| := abs_add_le _ _
      rw [hb]; nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]
    have h2 : Real.log (|t| + 3) ≤ ℓ + Real.log b := by
      rw [hℓ, ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have haa : a ^ e * a ^ (-e) = 1 := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hexp : Real.exp (σ ^ 2 - (t - t₀) ^ 2) ≤ Real.exp 1 * Real.exp (-(t - t₀) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hbu : b ^ 3 * Real.exp (-(t - t₀) ^ 2) ≤ Real.exp (9 / 4) := by
    have := bound_aux (u := t - t₀); rwa [← hb] at this
  have hlogt : 0 ≤ Real.log (|t| + 3) := by linarith [log_ge_one (t := t)]
  have hape : 0 ≤ a ^ (-e) := by positivity
  calc ‖F (σ + t * I)‖ * Real.exp (σ ^ 2 - (t - t₀) ^ 2) * a ^ (-e)
      ≤ (K * (a ^ e * b ^ e) * Real.log (|t| + 3)) *
          (Real.exp 1 * Real.exp (-(t - t₀) ^ 2)) * a ^ (-e) := by
        gcongr
        exact hF.trans (by gcongr)
    _ = K * b ^ e * Real.log (|t| + 3) * Real.exp 1 * Real.exp (-(t - t₀) ^ 2) *
          (a ^ e * a ^ (-e)) := by ring
    _ ≤ K * b ^ 2 * (ℓ * b) * Real.exp 1 * Real.exp (-(t - t₀) ^ 2) * 1 := by
        rw [haa]; gcongr
    _ = K * Real.exp 1 * ℓ * (b ^ 3 * Real.exp (-(t - t₀) ^ 2)) := by ring
    _ ≤ K * Real.exp 1 * ℓ * Real.exp (9 / 4) := by gcongr
    _ = K * Real.exp (13 / 4) * ℓ := by
        rw [show (13 / 4 : ℝ) = 1 + 9 / 4 by norm_num, Real.exp_add]; ring

lemma growth_aux {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * (4 * (2 + 4 * x) * Real.exp (2 * x)) * Real.exp 1 ≤ Real.exp (5 * Real.exp (2 * x)) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : 2 + 4 * x ≤ 2 * Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp 1
    have he : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
  have hx2 : 4 + 5 * x ≤ 5 * Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); nlinarith
  calc (1 + x) * (4 * (2 + 4 * x) * Real.exp (2 * x)) * Real.exp 1
      ≤ Real.exp x * (4 * (2 * Real.exp (2 * x)) * Real.exp (2 * x)) * Real.exp 1 := by
        gcongr
    _ = 8 * Real.exp (5 * x + 1) := by
        rw [show 5 * x + 1 = x + 2 * x + 2 * x + 1 by ring, Real.exp_add, Real.exp_add,
          Real.exp_add]; ring
    _ ≤ Real.exp 3 * Real.exp (5 * x + 1) := by gcongr
    _ = Real.exp (4 + 5 * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (5 * Real.exp (2 * x)) := Real.exp_le_exp.mpr hx2

lemma h_growth (t₀ : ℝ) : ∃ c < Real.pi / (1 - 0), ∃ B,
    h t₀ =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 1)]
      fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  refine ⟨2, by rw [sub_zero, div_one]; linarith [Real.pi_gt_three], 5, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 1),
      2 ≤ |z.im| :=
    (tendsto_comap.eventually (eventually_ge_atTop 2)).filter_mono inf_le_left
  have h2 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 1),
      z ∈ Complex.re ⁻¹' Ioo 0 1 :=
    (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
  filter_upwards [h1, h2] with z hz hU
  obtain ⟨hre0, hre1⟩ := hU
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_h]
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hz; norm_num at hz
  have hF : ‖F z‖ ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) := by
    rw [F_eq hz1, norm_mul]
    gcongr
    · calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + |z.im| := by
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
          rw [abs_of_neg (by linarith)]; linarith
    · exact norm_zeta_le_strip hre0.le hre1.le hz
  have hE : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (z.im - t₀)]
  have hA : (1 + |t₀|) ^ (-((3 - z.re) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by linarith)
  calc ‖F z‖ * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) * (1 + |t₀|) ^ (-((3 - z.re) / 2))
      ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) * Real.exp 1 * 1 := by
        gcongr
    _ ≤ Real.exp (5 * Real.exp (2 * |z.im|)) := by
        rw [mul_one]; exact growth_aux (abs_nonneg _)

/-- Phragmén–Lindelöf: |F(σ + it₀)| ≤ M (1+|t₀|)^{(3−σ)/2} log(|t₀|+3) on the closed strip. -/
lemma F_strip_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ t₀ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ‖F (σ + t₀ * I)‖ ≤ M * (1 + |t₀|) ^ ((3 - σ) / 2) * Real.log (|t₀| + 3) := by
  obtain ⟨K, hK, hKb⟩ := F_line_bounds
  refine ⟨K * Real.exp (13 / 4), by positivity, fun σ t₀ hσ0 hσ1 => ?_⟩
  have hPL := PhragmenLindelof.vertical_strip (f := h t₀) (a := 0) (b := 1)
    (C := K * Real.exp (13 / 4) * Real.log (|t₀| + 3)) (z := (σ : ℂ) + t₀ * I)
    (h_differentiable t₀).diffContOnCl (h_growth t₀)
    (fun z hz => by
      have hz' : z = ((0 : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      refine h_line_bound le_rfl zero_le_one hK ?_
      have := (hKb z.im).2
      rw [show ((3 : ℝ) - 0) / 2 = 3 / 2 by norm_num]
      simpa using this)
    (fun z hz => by
      have hz' : z = ((1 : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      refine h_line_bound zero_le_one le_rfl hK ?_
      have := (hKb z.im).1
      rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num]
      simpa using this)
    (by simpa using hσ0) (by simpa using hσ1)
  rw [norm_h] at hPL
  have hre : ((σ : ℂ) + t₀ * I).re = σ := by simp
  have him : ((σ : ℂ) + t₀ * I).im = t₀ := by simp
  rw [hre, him, sub_self] at hPL
  have ha : 0 < (1 + |t₀|) ^ (-((3 - σ) / 2)) := by positivity
  have hae : (1 + |t₀|) ^ ((3 - σ) / 2) * (1 + |t₀|) ^ (-((3 - σ) / 2)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  have hexp : 1 ≤ Real.exp (σ ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
  have hF0 : 0 ≤ ‖F (σ + t₀ * I)‖ := norm_nonneg _
  have key : ‖F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-((3 - σ) / 2))
      ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) := by
    refine le_trans ?_ hPL
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hF0 ha.le)
    nlinarith
  calc ‖F (σ + t₀ * I)‖
      = ‖F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-((3 - σ) / 2)) * (1 + |t₀|) ^ ((3 - σ) / 2) := by
        rw [mul_assoc, mul_comm ((1 + |t₀|) ^ (-((3 - σ) / 2))), hae, mul_one]
    _ ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) * (1 + |t₀|) ^ ((3 - σ) / 2) := by
        gcongr
    _ = _ := by ring

/-- **Lindelöf's convexity bound (1908).** There is C with
|ζ(σ + it)| ≤ C |t|^{(1−σ)/2} log|t| for all 0 ≤ σ ≤ 1 and |t| ≥ 3. -/
theorem riemannZeta_convexity_bound : ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 → 3 ≤ |t| →
    ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ((1 - σ) / 2) * Real.log |t| := by
  obtain ⟨M, hM, hMb⟩ := F_strip_bound
  refine ⟨8 * M, fun σ t hσ0 hσ1 ht => ?_⟩
  have ht0 : 0 < |t| := by linarith
  have hne : (σ : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht; norm_num at ht
  have hζ : riemannZeta (σ + t * I) = F (σ + t * I) / (σ + t * I - 1) := by
    rw [F_eq hne]
    field_simp [sub_ne_zero.mpr hne]
  have hden : |t| ≤ ‖(σ : ℂ) + t * I - 1‖ := by
    calc |t| = |((σ : ℂ) + t * I - 1).im| := by simp
      _ ≤ _ := Complex.abs_im_le_norm _
  set e : ℝ := (1 - σ) / 2 with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have he1 : e ≤ 1 := by rw [he]; linarith
  have hsplit : (1 + |t|) ^ ((3 - σ) / 2) = (1 + |t|) * (1 + |t|) ^ e := by
    rw [show (3 - σ) / 2 = 1 + e by rw [he]; ring, Real.rpow_add (by positivity), Real.rpow_one]
  have hq : (1 + |t|) / |t| ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  have hpe : (1 + |t|) ^ e ≤ 2 * |t| ^ e := by
    calc (1 + |t|) ^ e ≤ (2 * |t|) ^ e := Real.rpow_le_rpow (by positivity) (by linarith) he0
      _ = 2 ^ e * |t| ^ e := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 2 * |t| ^ e := by
          gcongr
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  have hlog : Real.log (|t| + 3) ≤ 2 * Real.log |t| := by
    have h1 : Real.log (|t| + 3) ≤ Real.log (2 * |t|) := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * |t|) = Real.log 2 + Real.log |t| := Real.log_mul (by norm_num) ht0.ne'
    have h3 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log (|t| + 3) := by linarith [log_ge_one (t := t)]
  have hb := hMb σ t hσ0 hσ1
  rw [hζ, norm_div, div_le_iff₀ (lt_of_lt_of_le ht0 hden)]
  calc ‖F (σ + t * I)‖ ≤ M * (1 + |t|) ^ ((3 - σ) / 2) * Real.log (|t| + 3) := hb
    _ = M * ((1 + |t|) / |t|) * (1 + |t|) ^ e * Real.log (|t| + 3) * |t| := by
        rw [hsplit]; field_simp
    _ ≤ M * 2 * (2 * |t| ^ e) * (2 * Real.log |t|) * |t| := by gcongr
    _ = 8 * M * |t| ^ e * Real.log |t| * |t| := by ring
    _ ≤ 8 * M * |t| ^ e * Real.log |t| * ‖(σ : ℂ) + t * I - 1‖ := by
        have : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
        gcongr

/-- The convexity bound on the critical line: |ζ(1/2 + it)| ≤ C |t|^{1/4} log|t| for |t| ≥ 3. -/
theorem riemannZeta_half_convexity_bound : ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 : ℝ) * Real.log |t| := by
  obtain ⟨C, hC⟩ := riemannZeta_convexity_bound
  refine ⟨C, fun t ht => ?_⟩
  have := hC (1 / 2) t (by norm_num) (by norm_num) ht
  rw [show ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 by norm_num] at this
  simpa using this

end LeanClassics.Lindelof
