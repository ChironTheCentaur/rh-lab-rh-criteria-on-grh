/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCWeilArch.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import LeanClassics.WeilPositivity
import Zeta23.GammaFacts.Complete
import Zeta23.GammaFacts.Mu
import Zeta23.ExplicitFormula.Bridge

/-!
# The archimedean term of the explicit formula in formal-conjectures' form

zeta23's `literatureRHS` (Iwaniec–Kowalski Thm 5.12) carries the archimedean place as
`(1/2π) ∫ h(τ) [Re ψ(1/4 + iτ/2) − log π] dτ`, `h = paperFT k`. formal-conjectures' `weilArchimedean` (Connes 2026,
§4.1, in additive form) is `(log 4π + γ) k(0) + ∫_{x>0} (k(x) + k(−x) − 2e^{−x/2} k(0)) e^{x/2}/(e^x − e^{−x}) dx`.
This file proves, for every `k ∈ C_c²(ℝ, ℂ)`,

  `(1/2π) ∫ h(τ) [Re ψ(1/4 + iτ/2) − log π] dτ = −archC k`        (`gammaTerm_eq_neg_archC`)

where `archC` is `weilArchimedean` with complex values. Route:
* digamma series on the line `Re = 1/4` (zeta23's `MuFields.re_digamma_vertical`):
  `Re ψ(1/4 + iτ/2) = −γ − w_{1/2}(τ) + Σ_n (1/(n+1) − w_{2n+5/2}(τ))`, `w_c(τ) = 2c/(c² + τ²)`;
* `w_c` is the Fourier transform of `e^{−c|u|}`, so `(1/2π) ∫ h w_c = ∫ k(u) e^{−c|u|} du`; the terms of the series are
  nonnegative and their sum is `2πμ + const`, so the series integrates termwise (zeta23's `h·μ` integrability);
* on `x > 0`, `Σ_n e^{−2(n+1)x} = e^{−2x}/(1 − e^{−2x})`, and the leftover `2k(0) ∫_{x>0} e^{−x}/(1 + e^{−x}) dx` is
  `log 4 · k(0)`, which turns `γ + log π` into `log 4π + γ`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate FourierTransform Real

noncomputable section

namespace LeanClassics.FCWeilArch

open Zeta23 Zeta23.EF

/-! ### Part 1: the digamma series, integrated termwise -/

/-- `w c τ = 2c/(c² + τ²)`, the Fourier transform of `e^{−c|u|}`. -/
def w (c τ : ℝ) : ℝ := 2 * c / (c ^ 2 + τ ^ 2)

lemma w_nonneg {c : ℝ} (hc : 0 ≤ c) (τ : ℝ) : 0 ≤ w c τ := by unfold w; positivity

lemma w_le {c : ℝ} (hc : 0 < c) (τ : ℝ) : w c τ ≤ 2 / c := by
  unfold w
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [sq_nonneg τ]

lemma continuous_w {c : ℝ} (hc : 0 < c) : Continuous (w c) := by
  unfold w
  exact continuous_const.div (by fun_prop) fun τ => by positivity

lemma sub_I_mul_ne_zero {c : ℝ} (hc : c ≠ 0) (τ : ℝ) : (c : ℂ) - I * τ ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; exact hc this

lemma neg_sub_I_mul_ne_zero {c : ℝ} (hc : c ≠ 0) (τ : ℝ) : (-c : ℂ) - I * τ ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; exact hc this

/-- `∫_ℝ e^{−c|u|} e^{−iτu} du = 2c/(c² + τ²)`. -/
theorem integral_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ∫ u : ℝ, (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u) = (w c τ : ℂ) := by
  have hIic : IntegrableOn (fun u : ℝ => cexp ((c - I * τ) * u)) (Iic 0) :=
    integrableOn_exp_mul_complex_Iic (by simpa using hc) 0
  have hIoi : IntegrableOn (fun u : ℝ => cexp ((-c - I * τ) * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hc) 0
  have eIic : EqOn (fun u : ℝ => (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((c - I * τ) * u)) (Iic 0) := by
    intro u hu
    simp only [mem_Iic] at hu
    simp only [abs_of_nonpos hu, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have eIoi : EqOn (fun u : ℝ => (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((-c - I * τ) * u)) (Ioi 0) := by
    intro u hu
    simp only [mem_Ioi] at hu
    simp only [abs_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hIic.congr_fun eIic.symm measurableSet_Iic)
    (hIoi.congr_fun eIoi.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic eIic, setIntegral_congr_fun measurableSet_Ioi eIoi,
    integral_exp_mul_complex_Iic (by simpa using hc) 0, integral_exp_mul_complex_Ioi (by simpa using hc) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 := sub_I_mul_ne_zero hc.ne' τ
  have h2 := neg_sub_I_mul_ne_zero hc.ne' τ
  have h3 : (c : ℂ) ^ 2 + (τ : ℂ) ^ 2 ≠ 0 := by
    rw [show (c : ℂ) ^ 2 + (τ : ℂ) ^ 2 = ((c ^ 2 + τ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by positivity : (c ^ 2 + τ ^ 2 : ℝ) ≠ 0)
  unfold w
  push_cast
  rw [neg_div, ← sub_eq_add_neg, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    Integrable (fun u : ℝ => (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u)) := by
  have hIic : IntegrableOn (fun u : ℝ => cexp ((c - I * τ) * u)) (Iic 0) :=
    integrableOn_exp_mul_complex_Iic (by simpa using hc) 0
  have hIoi : IntegrableOn (fun u : ℝ => cexp ((-c - I * τ) * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hc) 0
  have eIic : EqOn (fun u : ℝ => (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((c - I * τ) * u)) (Iic 0) := by
    intro u hu
    simp only [mem_Iic] at hu
    simp only [abs_of_nonpos hu, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have eIoi : EqOn (fun u : ℝ => (Real.exp (-c * |u|) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((-c - I * τ) * u)) (Ioi 0) := by
    intro u hu
    simp only [mem_Ioi] at hu
    simp only [abs_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have := (hIic.congr_fun eIic.symm measurableSet_Iic).union
    (hIoi.congr_fun eIoi.symm measurableSet_Ioi)
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => (Real.exp (-c * |u|) : ℂ)) := by
  simpa using integrable_exp_neg_abs_mul hc 0

/-- `∫ k(u) e^{−c|u|} du = (1/2π) ∫ h(τ) w_c(τ) dτ`. -/
theorem integral_mul_exp_neg_abs {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (𝓕 k)) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, k u * (Real.exp (-c * |u|) : ℂ) = (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ * (w c τ : ℂ) := by
  rw [integral_k_mul_weight hk hki hFk (integrable_exp_neg_abs hc)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only
  rw [integral_exp_neg_abs_mul hc]

/-- Inversion at `0`: `k(0) = (1/2π) ∫ h`. -/
theorem k_zero_eq {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k) (hFk : Integrable (𝓕 k)) :
    k 0 = (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ := by
  rw [paper_inversion hk hki hFk 0]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp

/-- The terms of the digamma series on `Re = 1/4` (after `t = τ/2`): `1/(n+1) − w_{2n+5/2}(τ)`. -/
def t (n : ℕ) (τ : ℝ) : ℝ := 1 / ((n : ℝ) + 1) - w (2 * n + 5 / 2) τ

lemma t_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ t n τ := by
  unfold t
  have h := w_le (c := 2 * n + 5 / 2) (by positivity) τ
  have : 2 / (2 * (n : ℝ) + 5 / 2) ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

lemma t_le (n : ℕ) (τ : ℝ) : t n τ ≤ 1 / ((n : ℝ) + 1) := by
  unfold t; linarith [w_nonneg (c := 2 * n + 5 / 2) (by positivity) τ]

lemma continuous_t (n : ℕ) : Continuous (t n) := by
  unfold t; exact continuous_const.sub (continuous_w (by positivity))

lemma w_quarter (τ : ℝ) : (1 / 4 : ℝ) / ((1 / 4) ^ 2 + (τ / 2) ^ 2) = w (1 / 2) τ := by
  unfold w; field_simp; ring

lemma w_shift (n : ℕ) (τ : ℝ) :
    ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (τ / 2) ^ 2) = w (2 * n + 5 / 2) τ := by
  unfold w; field_simp; ring

lemma summable_t (τ : ℝ) : Summable fun n => t n τ := by
  refine (MuFields.summable_re_terms (a := 1 / 4) (by norm_num) (by norm_num) (τ / 2)).congr fun n => ?_
  rw [t, ← w_shift]

/-- The digamma series for the bracket: `Re ψ(1/4 + iτ/2) − log π = −γ − log π − w_{1/2}(τ) + Σ_n t_n(τ)`. -/
lemma gammaBracket_eq (τ : ℝ) :
    gammaBracket τ = -Real.eulerMascheroniConstant - Real.log π - w (1 / 2) τ + ∑' n : ℕ, t n τ := by
  have h := MuFields.re_digamma_vertical (a := 1 / 4) (by norm_num) (by norm_num) (τ / 2)
  unfold gammaBracket
  rw [show (1 / 4 + I * (τ : ℂ) / 2) = ((1 / 4 : ℝ) : ℂ) + I * ((τ / 2 : ℝ) : ℂ) by push_cast; ring, h,
    w_quarter]
  have hs : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      = ∑' n : ℕ, t n τ := tsum_congr fun n => by rw [t, w_shift]
  rw [hs]
  ring

lemma mu_eq_bracket (τ : ℝ) : (mu τ : ℂ) = (1 / (2 * π) : ℂ) * (gammaBracket τ : ℂ) := by
  simp only [mu, gammaBracket]; push_cast; ring

/-- **Part 1.** For `k ∈ C_c²(ℝ, ℂ)`:
`(1/2π)∫ h [Re ψ(1/4+iτ/2) − log π] = (−γ − log π) k(0) − ∫ k e^{−|u|/2} + Σ_n (k(0)/(n+1) − ∫ k e^{−(2n+5/2)|u|})`. -/
theorem gammaTerm_series {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ * (gammaBracket τ : ℂ)
      = ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * k 0
        - (∫ u : ℝ, k u * (Real.exp (-(1 / 2) * |u|) : ℂ))
        + ∑' n : ℕ, (k 0 / ((n : ℂ) + 1)
            - ∫ u : ℝ, k u * (Real.exp (-(2 * n + 5 / 2) * |u|) : ℂ)) := by
  have hk : Continuous k := hk2.continuous
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hkc
  have hFk : Integrable (𝓕 k) := integrable_fourier_of_contDiff_two hk2 hkc
  have hh : Integrable (fun τ : ℝ => paperFT k τ) := integrable_paperFT_ofReal hFk
  set h : ℝ → ℂ := fun τ => paperFT k τ with hhdef
  have hbdd : ∀ {g : ℝ → ℝ} {C : ℝ}, Continuous g → (∀ τ, |g τ| ≤ C) →
      Integrable (fun τ => h τ * (g τ : ℂ)) := by
    intro g C hg hC
    refine hh.mul_bdd (c := C) (by fun_prop) (Eventually.of_forall fun τ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC τ
  have hw0 : Integrable (fun τ => h τ * (w (1 / 2) τ : ℂ)) :=
    hbdd (continuous_w (by norm_num)) fun τ => by
      rw [abs_of_nonneg (w_nonneg (by norm_num) τ)]; exact w_le (by norm_num) τ
  have htn : ∀ n : ℕ, Integrable (fun τ => h τ * (t n τ : ℂ)) := fun n =>
    hbdd (continuous_t n) fun τ => by rw [abs_of_nonneg (t_nonneg n τ)]; exact t_le n τ
  have hμ : Integrable (fun τ : ℝ => paperFT k τ * (mu τ : ℂ)) := integrable_paperFT_mul_mu hk2 hkc gammaFacts
  have hbr : Integrable (fun τ => h τ * (gammaBracket τ : ℂ)) := by
    refine (hμ.const_mul (2 * π : ℂ)).congr (Eventually.of_forall fun τ => ?_)
    simp only [hhdef, mu_eq_bracket]
    field_simp
  set T : ℝ → ℝ := fun τ => ∑' n : ℕ, t n τ with hT
  have hTeq : ∀ τ, h τ * (T τ : ℂ) = h τ * (gammaBracket τ : ℂ)
      + ((Real.eulerMascheroniConstant + Real.log π : ℝ) : ℂ) * h τ + h τ * (w (1 / 2) τ : ℂ) := by
    intro τ; rw [gammaBracket_eq τ]; simp only [hT, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_tsum]; ring
  have hTint : Integrable (fun τ => h τ * (T τ : ℂ)) :=
    ((hbr.add (hh.const_mul _)).add hw0).congr (Eventually.of_forall fun τ => (hTeq τ).symm)
  -- termwise integration of the series
  have hsum : Summable fun n : ℕ => ∫ τ, ‖h τ * (t n τ : ℂ)‖ := by
    refine summable_of_sum_range_le (c := ∫ τ, ‖h τ * (T τ : ℂ)‖)
      (fun n => integral_nonneg fun τ => norm_nonneg _) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => (htn n).norm]
    refine integral_mono (integrable_finsetSum _ fun n _ => (htn n).norm) hTint.norm fun τ => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (t_nonneg _ τ)]
    rw [← Finset.mul_sum, abs_of_nonneg (tsum_nonneg fun n => t_nonneg n τ)]
    exact mul_le_mul_of_nonneg_left
      ((summable_t τ).sum_le_tsum _ fun n _ => t_nonneg n τ) (norm_nonneg _)
  have hswap : ∫ τ, h τ * (T τ : ℂ) = ∑' n : ℕ, ∫ τ, h τ * (t n τ : ℂ) := by
    rw [integral_tsum_of_summable_integral_norm htn hsum]
    congr 1; ext τ
    rw [hT, Complex.ofReal_tsum, tsum_mul_left]
  -- each term
  have hterm : ∀ n : ℕ, (1 / (2 * π) : ℂ) * ∫ τ, h τ * (t n τ : ℂ)
      = k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * n + 5 / 2) * |u|) : ℂ) := by
    intro n
    have hc : (0 : ℝ) < 2 * n + 5 / 2 := by positivity
    have hwc : Integrable (fun τ => h τ * (w (2 * n + 5 / 2) τ : ℂ)) :=
      hbdd (continuous_w hc) fun τ => by rw [abs_of_nonneg (w_nonneg hc.le τ)]; exact w_le hc τ
    have e : (fun τ => h τ * (t n τ : ℂ)) =
        fun τ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * h τ - h τ * (w (2 * n + 5 / 2) τ : ℂ) := by
      ext τ; simp only [t]; push_cast; ring
    rw [e, integral_sub (hh.const_mul _) hwc, cintegral_const_mul, mul_sub,
      integral_mul_exp_neg_abs hk hki hFk hc, k_zero_eq hk hki hFk]
    push_cast
    ring
  -- assemble
  have hsplit : (fun τ => h τ * (gammaBracket τ : ℂ)) = fun τ =>
      ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * h τ - h τ * (w (1 / 2) τ : ℂ)
        + h τ * (T τ : ℂ) := by
    ext τ; rw [gammaBracket_eq τ]; simp only [hT, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_tsum]; ring
  have hB : Integrable (fun τ => ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * h τ) :=
    hh.const_mul _
  have hA : Integrable (fun τ => ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * h τ
      - h τ * (w (1 / 2) τ : ℂ)) := hB.sub hw0
  rw [hsplit, integral_add hA hTint, integral_sub hB hw0,
    cintegral_const_mul, hswap, mul_add, mul_sub, ← tsum_mul_left]
  simp only [hterm]
  rw [integral_mul_exp_neg_abs hk hki hFk (by norm_num : (0 : ℝ) < 1 / 2), k_zero_eq hk hki hFk]
  ring

/-! ### Part 2: from the series to formal-conjectures' archimedean integral -/

/-- formal-conjectures' `weilArchimedean`, with complex values:
`(log 4π + γ) k(0) + ∫_{x>0} (k(x) + k(−x) − 2e^{−x/2} k(0)) e^{x/2}/(e^x − e^{−x}) dx`. -/
def archC (k : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * π) + Real.eulerMascheroniConstant : ℝ) : ℂ) * k 0 +
    ∫ x in Ioi (0 : ℝ), (k x + k (-x) - 2 * (Real.exp (-x / 2) : ℂ) * k 0) * (Real.exp (x / 2) : ℂ)
      / ((Real.exp x - Real.exp (-x) : ℝ) : ℂ)

/-- `∫_ℝ k(u) e^{−c|u|} du = ∫_{x>0} (k(x) + k(−x)) e^{−cx} dx`. -/
lemma integral_abs_split {k : ℝ → ℂ} (hk : Continuous k) (hkc : HasCompactSupport k) (c : ℝ) :
    ∫ u : ℝ, k u * (Real.exp (-c * |u|) : ℂ)
      = ∫ x in Ioi (0 : ℝ), (k x + k (-x)) * (Real.exp (-c * x) : ℂ) := by
  set φ : ℝ → ℂ := fun u => k u * (Real.exp (-c * |u|) : ℂ) with hφ
  have hφi : Integrable φ :=
    (hk.mul (by fun_prop)).integrable_of_hasCompactSupport (hkc.mul_right)
  have hφn : Integrable (fun x => φ (-x)) := hφi.comp_neg
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hφi.integrableOn hφi.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero, add_comm,
    ← integral_add hφi.integrableOn hφn.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [hφ, abs_neg, abs_of_pos (show (0 : ℝ) < x from hx)]
  ring

/-- `∫_{x>0} e^{−ax} dx = 1/a`. -/
lemma integral_exp_neg_Ioi_zero' {a : ℝ} (ha : 0 < a) : ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = 1 / a := by
  rw [integral_exp_mul_Ioi (by linarith : -a < 0) 0]; simp

lemma exp_two_mul_pow (x : ℝ) (n : ℕ) :
    Real.exp (-(2 * ((n : ℝ) + 1)) * x) = Real.exp (-2 * x) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `Σ_n e^{−2(n+1)x} = e^{−2x}/(1 − e^{−2x})` for `x > 0`. -/
lemma tsum_exp_two {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, Real.exp (-(2 * ((n : ℝ) + 1)) * x) = Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
  have h0 : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
  have h1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [exp_two_mul_pow, pow_succ, tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  rw [div_eq_inv_mul]

lemma summable_exp_two {x : ℝ} (hx : 0 < x) : Summable fun n : ℕ => Real.exp (-(2 * ((n : ℝ) + 1)) * x) := by
  have h0 : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
  have h1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [exp_two_mul_pow, pow_succ]
  exact (summable_geometric_of_lt_one h0 h1).mul_right _

/-- `1/(e^{2x} − 1)`, written `e^{−2x}/(1 − e^{−2x})`, is at most `1/(2x(1+x))` for `x > 0`. -/
lemma geom_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) ≤ 1 / (2 * x * (1 + x)) := by
  have he := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * x)
  have hpos : 0 < Real.exp (2 * x) - 1 := by nlinarith
  have e : Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) = 1 / (Real.exp (2 * x) - 1) := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    have : Real.exp (2 * x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [e, div_le_div_iff₀ hpos (by positivity)]
  nlinarith

lemma geom_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
  have h1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_nonneg (Real.exp_pos _).le (by linarith)

/-- `F(x) = 2k(0) − e^{−x/2}(k(x) + k(−x))` vanishes at `0` and is Lipschitz on `[0, ∞)`. -/
lemma lipschitz_F {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    ∃ L : ℝ, ∀ x : ℝ, 0 ≤ x →
      ‖2 * k 0 - (Real.exp (-x / 2) : ℂ) * (k x + k (-x))‖ ≤ L * x := by
  have hk1 : ContDiff ℝ 1 k := hk2.of_le (by norm_num)
  have hdk : Continuous (deriv k) := hk1.continuous_deriv le_rfl
  obtain ⟨M0, hM0⟩ := hk2.continuous.bounded_above_of_compact_support hkc
  obtain ⟨M1, hM1⟩ := hdk.bounded_above_of_compact_support hkc.deriv
  set F : ℝ → ℂ := fun x => 2 * k 0 - (Real.exp (-x / 2) : ℂ) * (k x + k (-x)) with hF
  set F' : ℝ → ℂ := fun x => -(((-(1 / 2) * Real.exp (-x / 2) : ℝ) : ℂ) * (k x + k (-x))
      + (Real.exp (-x / 2) : ℂ) * (deriv k x + (-1 : ℝ) • deriv k (-x))) with hF'
  have hder : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hkx : HasDerivAt k (deriv k x) x := (hk1.differentiable one_ne_zero x).hasDerivAt
    have hkn : HasDerivAt (fun y => k (-y)) ((-1 : ℝ) • deriv k (-x)) x := by
      have h1 : HasDerivAt k (deriv k (-x)) (-x) := (hk1.differentiable one_ne_zero (-x)).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg x
      exact h1.scomp x h2
    have he : HasDerivAt (fun y : ℝ => (Real.exp (-y / 2) : ℂ)) ((-(1 / 2) * Real.exp (-x / 2) : ℝ)) x := by
      have : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-x / 2) * (-1 / 2)) x :=
        (Real.hasDerivAt_exp _).comp x ((hasDerivAt_neg x).div_const 2)
      convert this.ofReal_comp using 1; push_cast; ring
    have := (hasDerivAt_const x (2 * k 0)).sub (he.mul (hkx.add hkn))
    refine this.congr_deriv ?_
    simp only [hF', zero_sub, Pi.add_apply]
  set C : ℝ := (1 / 2) * (2 * M0) + 2 * M1 with hC
  have hbd : ∀ x : ℝ, 0 ≤ x → ‖F' x‖ ≤ C := by
    intro x hx
    have he1 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 ≤ Real.exp (-x / 2) := (Real.exp_pos _).le
    simp only [hF', norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith), abs_of_nonneg he0]
    have h1 : ‖k x + k (-x)‖ ≤ 2 * M0 := (norm_add_le _ _).trans (by linarith [hM0 x, hM0 (-x)])
    have h2 : ‖deriv k x + (-1 : ℝ) • deriv k (-x)‖ ≤ 2 * M1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_neg, norm_one, one_mul]; linarith [hM1 x, hM1 (-x)]
    have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
    have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
    calc -(-(1 / 2) * Real.exp (-x / 2)) * ‖k x + k (-x)‖ + Real.exp (-x / 2) * ‖deriv k x + (-1 : ℝ) • deriv k (-x)‖
        ≤ (1 / 2) * (2 * M0) + 1 * (2 * M1) := by
          gcongr
          · nlinarith
        _ = C := by rw [hC]; ring
  refine ⟨C, fun x hx => ?_⟩
  have hF0 : F 0 = 0 := by simp [hF]; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := F') (a := 0) (b := x)
    (fun y _ => (hder y).hasDerivWithinAt) (fun y hy => hbd y hy.1) x ⟨hx, le_rfl⟩
  rw [hF0, sub_zero, sub_zero] at this
  exact this

/-- `∫_{x>0} e^{−x}/(1 + e^{−x}) dx = log 2`. -/
lemma integrableOn_log_two_integrand :
    IntegrableOn (fun x => Real.exp (-x) / (1 + Real.exp (-x))) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' ?_ ?_
  · exact (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity) :
      Continuous fun x : ℝ => Real.exp (-x) / (1 + Real.exp (-x))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)), neg_one_mul]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-x)])

lemma integral_log_two : ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (1 + Real.exp (-x)) = Real.log 2 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => -Real.log (1 + Real.exp (-x)))
      (Real.exp (-x) / (1 + Real.exp (-x))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
      have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
      simpa using this
    have := (h1.log (by positivity)).neg
    convert this using 1
    ring
  have hint := integrableOn_log_two_integrand
  have htend : Tendsto (fun x => -Real.log (1 + Real.exp (-x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    simpa using this
  have hc : Continuous fun x : ℝ => -Real.log (1 + Real.exp (-x)) :=
    ((by fun_prop : Continuous fun x : ℝ => 1 + Real.exp (-x)).log fun x => by positivity).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun x => -Real.log (1 + Real.exp (-x)))
    hc.continuousWithinAt hderiv hint htend]
  norm_num

/-- `‖F(x)‖ e^{−2x}/(1 − e^{−2x})` is integrable on `(0, ∞)`. -/
lemma integrableOn_F_geom {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    IntegrableOn (fun x => ‖2 * k 0 - (Real.exp (-x / 2) : ℂ) * (k x + k (-x))‖ *
      (Real.exp (-2 * x) / (1 - Real.exp (-2 * x)))) (Ioi 0) := by
  obtain ⟨L, hL⟩ := lipschitz_F hk2 hkc
  obtain ⟨M0, hM0⟩ := hk2.continuous.bounded_above_of_compact_support hkc
  set B : ℝ → ℝ := fun x => ‖2 * k 0 - (Real.exp (-x / 2) : ℂ) * (k x + k (-x))‖ *
      (Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) with hB
  have hcont : ContinuousOn B (Ioi 0) := by
    refine ContinuousOn.mul (Continuous.continuousOn (by
      have := hk2.continuous; fun_prop)) ?_
    refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by simp only [mem_Ioi] at hx; linarith)
    linarith
  have hmeas : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s → AEStronglyMeasurable B (volume.restrict s) :=
    fun s hs hsm => (hcont.mono hs).aestronglyMeasurable hsm
  set MF : ℝ := 2 * ‖k 0‖ + 2 * M0 with hMF
  have hMF0 : 0 ≤ MF := by have := (norm_nonneg _).trans (hM0 0); positivity
  have hFb : ∀ x : ℝ, 0 ≤ x → ‖2 * k 0 - (Real.exp (-x / 2) : ℂ) * (k x + k (-x))‖ ≤ MF := by
    intro x hx
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h1 : ‖k x + k (-x)‖ ≤ 2 * M0 := (norm_add_le _ _).trans (by linarith [hM0 x, hM0 (-x)])
    have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg (k x + k (-x)), Real.exp_pos (-x / 2)]
  have h01 : IntegrableOn B (Ioc 0 1) := by
    refine (integrableOn_const (C := |L| / 2) measure_Ioc_lt_top.ne).mono'
      (hmeas _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (geom_nonneg hx0))]
    calc B x ≤ (L * x) * (1 / (2 * x * (1 + x))) :=
          mul_le_mul (hL x hx0.le) (geom_le hx0) (geom_nonneg hx0) ((norm_nonneg _).trans (hL x hx0.le))
      _ = L / (2 * (1 + x)) := by field_simp
      _ ≤ |L| / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [le_abs_self L, abs_nonneg L]
  have h1i : IntegrableOn B (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ => MF / 2 * x ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine hdom.mono' (hmeas _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (geom_nonneg hx0)),
      Real.rpow_neg hx0.le, Real.rpow_two]
    calc B x ≤ MF * (1 / (2 * x * (1 + x))) :=
          mul_le_mul (hFb x hx0.le) (geom_le hx0) (geom_nonneg hx0) (by positivity)
      _ ≤ MF / 2 * (x ^ 2)⁻¹ := by
          rw [show MF / 2 * (x ^ 2)⁻¹ = MF * (1 / (2 * x * x)) by field_simp]
          gcongr
          nlinarith
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1i

/-- The pointwise identity on `x > 0` behind the `log 4` term. -/
lemma jint_eq {x : ℝ} (hx : 0 < x) (k0 K : ℂ) :
    (K - 2 * (Real.exp (-x / 2) : ℂ) * k0) * (Real.exp (x / 2) : ℂ) / ((Real.exp x - Real.exp (-x) : ℝ) : ℂ)
      = -2 * k0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)
        - (2 * k0 - (Real.exp (-x / 2) : ℂ) * K) * ((Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) : ℝ) : ℂ)
        + K * (Real.exp (-(1 / 2) * x) : ℂ) := by
  set a := Real.exp (-x / 2) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e3 : Real.exp (-x) = a ^ 2 := by rw [ha, sq, ← Real.exp_add]; ring_nf
  have e1 : Real.exp (x / 2) = a⁻¹ := by rw [ha, ← Real.exp_neg]; ring_nf
  have e2 : Real.exp x = (a ^ 2)⁻¹ := by rw [← e3, ← Real.exp_neg, neg_neg]
  have e4 : Real.exp (-2 * x) = a ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← e3, sq, ← Real.exp_add]; ring_nf
  have e5 : Real.exp (-(1 / 2) * x) = a := by rw [ha]; ring_nf
  rw [e1, e2, e3, e4, e5]
  have h4 : (1 - a ^ 4 : ℝ) ≠ 0 := by nlinarith [pow_pos ha0 2, pow_pos ha0 4, pow_lt_one₀ ha0.le ha1 (by norm_num : 4 ≠ 0)]
  have h2 : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  have hd : ((a ^ 2)⁻¹ - a ^ 2 : ℝ) ≠ 0 := by
    have : a ^ 2 < 1 := pow_lt_one₀ ha0.le ha1 (by norm_num)
    have : 1 < (a ^ 2)⁻¹ := one_lt_inv₀ (by positivity) |>.2 this
    nlinarith
  have hc4 : (1 - (a : ℂ) ^ 4) ≠ 0 := by exact_mod_cast h4
  have hc2 : (1 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h2
  have hcd : (((a : ℂ) ^ 2)⁻¹ - (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  push_cast
  field_simp
  ring

/-- **Part 2.** The digamma series of Part 1 equals `−archC k`. -/
theorem series_eq_neg_archC {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * k 0
        - (∫ u : ℝ, k u * (Real.exp (-(1 / 2) * |u|) : ℂ))
        + ∑' n : ℕ, (k 0 / ((n : ℂ) + 1)
            - ∫ u : ℝ, k u * (Real.exp (-(2 * n + 5 / 2) * |u|) : ℂ))
      = -archC k := by
  have hk : Continuous k := hk2.continuous
  set K : ℝ → ℂ := fun x => k x + k (-x) with hK
  set F : ℝ → ℂ := fun x => 2 * k 0 - (Real.exp (-x / 2) : ℂ) * K x with hF
  set g : ℝ → ℝ := fun x => Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) with hg
  have hKc : Continuous K := hk.add (hk.comp continuous_neg)
  have hKcs : HasCompactSupport K := hkc.add (hkc.comp_homeomorph (Homeomorph.neg ℝ))
  have hFc : Continuous F := by simp only [hF]; fun_prop
  obtain ⟨M0, hM0⟩ := hk.bounded_above_of_compact_support hkc
  -- integrability facts
  have hKe : ∀ c : ℝ, IntegrableOn (fun x => K x * (Real.exp (-c * x) : ℂ)) (Ioi 0) := fun c =>
    ((hKc.mul (by fun_prop)).integrable_of_hasCompactSupport hKcs.mul_right).integrableOn
  have hE : ∀ n : ℕ, IntegrableOn (fun x : ℝ => (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ)) (Ioi 0) :=
    fun n => (exp_neg_integrableOn_Ioi 0 (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))).ofReal
  have hFb : ∀ x : ℝ, 0 < x → ‖F x‖ ≤ 2 * ‖k 0‖ + 2 * M0 := by
    intro x hx
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h1 : ‖K x‖ ≤ 2 * M0 := (norm_add_le _ _).trans (by linarith [hM0 x, hM0 (-x)])
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg (K x), Real.exp_pos (-x / 2)]
  have hGn : ∀ n : ℕ, IntegrableOn (fun x => (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x) (Ioi 0) := by
    intro n
    refine (hE n).mul_bdd (c := 2 * ‖k 0‖ + 2 * M0) hFc.aestronglyMeasurable ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => hFb x hx)
  -- each term of the series as an integral over (0, ∞)
  have hterm : ∀ n : ℕ, k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * n + 5 / 2) * |u|) : ℂ)
      = ∫ x in Ioi (0 : ℝ), (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x := by
    intro n
    rw [integral_abs_split hk hkc]
    have hcm : ∀ (c : ℂ) (f : ℝ → ℂ), ∫ x in Ioi (0 : ℝ), c * f x = c * ∫ x in Ioi (0 : ℝ), f x :=
      fun c f => integral_const_mul c f
    have e : ∀ x : ℝ, (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x
        = 2 * k 0 * (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) - K x * (Real.exp (-(2 * n + 5 / 2) * x) : ℂ) := by
      intro x
      simp only [hF]
      rw [show -(2 * (n : ℝ) + 5 / 2) * x = -(2 * ((n : ℝ) + 1)) * x + (-x / 2) by ring, Real.exp_add]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => e x),
      integral_sub ((hE n).const_mul _) (hKe _), hcm, integral_complex_ofReal,
      integral_exp_neg_Ioi_zero' (by positivity)]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [hK]
    push_cast
    field_simp
  -- the series, integrated termwise
  have hBint := integrableOn_F_geom hk2 hkc
  have hsum : Summable fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x‖ := by
    refine summable_of_sum_range_le (c := ∫ x in Ioi (0 : ℝ), ‖F x‖ * g x)
      (fun n => integral_nonneg fun x => norm_nonneg _) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => (hGn n).norm]
    refine setIntegral_mono_on (integrable_finsetSum _ fun n _ => (hGn n).norm) hBint measurableSet_Ioi
      fun x hx => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    show _ ≤ Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
    rw [← tsum_exp_two hx]
    exact (summable_exp_two hx).sum_le_tsum _ fun n _ => (Real.exp_pos _).le
  have hS : ∑' n : ℕ, (k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * n + 5 / 2) * |u|) : ℂ))
      = ∫ x in Ioi (0 : ℝ), F x * (g x : ℂ) := by
    simp_rw [hterm]
    rw [integral_tsum_of_summable_integral_norm hGn hsum]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_exp_two hx, mul_comm]
  -- the pointwise identity and the three integrable pieces
  have hP1 : IntegrableOn (fun x : ℝ => ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_log_two_integrand.ofReal
  have hP2 : IntegrableOn (fun x => F x * (g x : ℂ)) (Ioi 0) := by
    refine hBint.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine hFc.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
      have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by simp only [mem_Ioi] at hx; linarith)
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (geom_nonneg hx)]
  have hP3 := hKe (1 / 2)
  have hJ : ∫ x in Ioi (0 : ℝ), (k x + k (-x) - 2 * (Real.exp (-x / 2) : ℂ) * k 0) * (Real.exp (x / 2) : ℂ)
      / ((Real.exp x - Real.exp (-x) : ℝ) : ℂ)
      = -2 * k 0 * (Real.log 2 : ℂ) - (∫ x in Ioi (0 : ℝ), F x * (g x : ℂ))
        + ∫ x in Ioi (0 : ℝ), K x * (Real.exp (-(1 / 2) * x) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => jint_eq hx (k 0) (K x))]
    have hcm : ∀ (c : ℂ) (f : ℝ → ℂ), ∫ x in Ioi (0 : ℝ), c * f x = c * ∫ x in Ioi (0 : ℝ), f x :=
      fun c f => integral_const_mul c f
    have hQ1 : IntegrableOn (fun x : ℝ => -2 * k 0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)) (Ioi 0) :=
      hP1.const_mul _
    have hQ2 : IntegrableOn (fun x : ℝ => -2 * k 0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)
        - (2 * k 0 - (Real.exp (-x / 2) : ℂ) * K x) * ((Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) : ℝ) : ℂ))
        (Ioi 0) := hQ1.sub hP2
    rw [integral_add hQ2 hP3, integral_sub hQ1 hP2, hcm, integral_complex_ofReal, integral_log_two]
  rw [hS, integral_abs_split hk hkc, archC, hJ]
  have hl : Real.log (4 * π) = 2 * Real.log 2 + Real.log π := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hl]
  push_cast
  ring

/-- **The archimedean identity.** For `k ∈ C_c²(ℝ, ℂ)`, the Gamma term of zeta23's `literatureRHS` is
`−archC k`, formal-conjectures' `weilArchimedean` with complex values. -/
theorem gammaTerm_eq_neg_archC {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ * (gammaBracket τ : ℂ) = -archC k := by
  rw [gammaTerm_series hk2 hkc, series_eq_neg_archC hk2 hkc]

end LeanClassics.FCWeilArch
