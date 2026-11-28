/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/NymanPlancherel.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Plancherel's identity for integrable square-integrable functions on ℝ, and its Mellin form on the
line Re s = 1/2:

* `integral_norm_sq_fourier`: if `f ∈ L¹ ∩ L²(ℝ)` then `∫ |𝓕 f(ξ)|² dξ = ∫ |f(x)|² dx`, with `𝓕 f`
  Mathlib's pointwise Fourier integral `∫ e^{−2πixξ} f(x) dx`.
* `integral_norm_sq_mellin`: if `g` is measurable and bounded on `(0, 1]`, then
  `∫₀¹ |g(x)|² dx = ∫ |∫₀¹ g(x) x^{s(ξ) − 1} dx|² dξ`, `s(ξ) = 1/2 + 2πiξ`.

Proof. Mathlib defines the L² Fourier transform abstractly (`Lp.fourierTransformₗᵢ`, a linear isometry
extending the Schwartz-space transform). Tested against a smooth compactly supported `g`, it agrees
with the pointwise transform: as tempered distributions `𝓕 F = 𝓕 (F as a distribution)`
(`Lp.fourier_toTemperedDistribution_eq`), and `∫ 𝓕g · f = ∫ g · 𝓕f` for integrable `f` (Fubini,
`VectorFourier.integral_fourierIntegral_smul_eq_flip`). Locally integrable functions with equal
integrals against every such `g` agree almost everywhere (`ae_eq_of_integral_contDiff_smul_eq`), and
the isometry gives the identity. The Mellin form substitutes `x = e^{−u}` (`mellin_eq_fourier`).
-/
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.MellinInversion

open MeasureTheory FourierTransform Complex Set
open scoped ContDiff

noncomputable section

namespace LeanClassics.Nyman.Plancherel

lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  rw [← e3, ← e1, hnorm, e2, e4]

/-- `s(ξ) = 1/2 + 2πiξ`. -/
abbrev sLine (ξ : ℝ) : ℂ := 1 / 2 + 2 * Real.pi * ξ * I

/-- **Plancherel in Mellin form.** For `g` measurable and bounded on `(0, 1]`,
`∫₀¹ |g|² = ∫ |∫₀¹ g(x) x^{s(ξ) − 1} dx|² dξ` with `s(ξ) = 1/2 + 2πiξ`. -/
theorem integral_norm_sq_mellin {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1)‖ ^ 2 := by
  set gt : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator g with hgt
  have hgtm : Measurable gt := hg.indicator measurableSet_Ioc
  have hB0 : 0 ≤ B := by
    have := hB 1 ⟨one_pos, le_rfl⟩; exact (norm_nonneg _).trans this
  have hgtb : ∀ x, ‖gt x‖ ≤ B := fun x => by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [hgt, indicator_of_mem hx]; exact hB x hx
    · simp only [hgt, indicator_of_notMem hx, norm_zero]; exact hB0
  set φ : ℝ → ℂ := fun u => Real.exp (-(1 / 2) * u) • gt (Real.exp (-u)) with hφ
  have hφm : Measurable φ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
      (hgtm.comp (Real.measurable_exp.comp measurable_neg))
  have hφ0 : ∀ u, u < 0 → φ u = 0 := fun u hu => by
    have : Real.exp (-u) ∉ Ioc (0 : ℝ) 1 := fun h => by
      have := h.2; rw [Real.exp_le_one_iff] at this; linarith
    simp [hφ, hgt, indicator_of_notMem this]
  set E : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun u => Real.exp (-(1 / 2) * u) with hE
  have hEint : Integrable E :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2))).integrable_indicator
      measurableSet_Ici
  have hφb : ∀ u, ‖φ u‖ ≤ B * E u := fun u => by
    rcases lt_or_ge u 0 with hu | hu
    · rw [hφ0 u hu, norm_zero]
      exact mul_nonneg hB0 (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    · simp only [hφ, hE, indicator_of_mem (show u ∈ Ici (0:ℝ) from hu), norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hgtb _) (Real.exp_pos _).le
  have hφ1 : Integrable φ :=
    (hEint.const_mul B).mono' hφm.aestronglyMeasurable (Filter.Eventually.of_forall hφb)
  have hφ2 : MemLp φ 2 := by
    refine (memLp_two_iff_integrable_sq_norm hφm.aestronglyMeasurable).mpr ?_
    refine ((hEint.const_mul (B ^ 2))).mono' (hφm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hEu : E u ≤ 1 := by
      simp only [hE]
      by_cases hu : u ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hu, Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ u := hu
        linarith
      · rw [indicator_of_notMem hu]; norm_num
    have hE0 : 0 ≤ E u := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    calc ‖φ u‖ ^ 2 ≤ (B * E u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφb u) 2
      _ = B ^ 2 * (E u * E u) := by ring
      _ ≤ B ^ 2 * (E u * 1) := by gcongr
      _ = B ^ 2 * E u := by ring
  have hP := integral_norm_sq_fourier hφ1 hφ2
  -- the Fourier side
  have hF : ∀ ξ : ℝ, 𝓕 φ ξ = ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1) := by
    intro ξ
    have h := mellin_eq_fourier gt (s := sLine ξ)
    have hre : (sLine ξ).re = 1 / 2 := by simp [sLine]
    have him : (sLine ξ).im / (2 * Real.pi) = ξ := by
      simp [sLine]
    rw [hre, him] at h
    rw [show φ = fun u : ℝ => Real.exp (-(1 / 2) * u) • gt (Real.exp (-u)) from rfl, ← h, mellin,
      ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    by_cases h1 : x ∈ Iic (1 : ℝ)
    · have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
      simp only [indicator_of_mem h1, hgt, indicator_of_mem hx', smul_eq_mul]; ring
    · have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
      simp [indicator_of_notMem h1, hgt, indicator_of_notMem hx']
  -- the L² side
  have hL : ∫ u, ‖φ u‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 := by
    set h : ℝ → ℂ := fun x => ((‖gt x‖ ^ 2 : ℝ) : ℂ) with hh
    have hm := mellin_eq_fourier h (s := 1)
    simp only [Complex.one_re, Complex.one_im, zero_div] at hm
    have hlhs : mellin h 1 = ∫ x in Ioc (0 : ℝ) 1, (((‖g x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mellin, show Ioc (0 : ℝ) 1 = Ioi 0 ∩ Iic 1 from (Ioi_inter_Iic).symm,
        ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      by_cases h1 : x ∈ Iic (1 : ℝ)
      · have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
        simp [hh, hgt, indicator_of_mem h1, indicator_of_mem hx']
      · have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
        simp [hh, hgt, indicator_of_notMem h1, indicator_of_notMem hx']
    have hrhs : 𝓕 (fun u : ℝ => Real.exp (-1 * u) • h (Real.exp (-u))) 0 =
        ∫ u, (((‖φ u‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Real.fourier_real_eq]
      congr 1; ext u
      simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, hh, hφ, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Complex.real_smul]
      push_cast
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hlhs, hrhs, integral_complex_ofReal, integral_complex_ofReal] at hm
    exact_mod_cast hm.symm
  rw [← hL, ← hP]
  congr 1; ext ξ; rw [hF]

end LeanClassics.Nyman.Plancherel
