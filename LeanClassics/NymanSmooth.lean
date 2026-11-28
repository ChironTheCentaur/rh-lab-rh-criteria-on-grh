/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/NymanSmooth.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Under the Riemann hypothesis, smoothed Möbius sums approximate 1/ζ uniformly on vertical lines:
for 0 < ε ≤ 1/4 there is C with

  |∑ μ(n) n^{−w} S(n/N) − 1/ζ(w)| ≤ C N^{−ε/2} (1 + |t|)^{1/8},   w = 1/2 + ε + it,

for all N ≥ 1 and real t, where S = `Smooth1 ν κ` is PNT+'s smoothed indicator of (0, 1] (S(x) = 1
for x ≤ 1 − κ log 2, S(x) = 0 for x ≥ 1 + 2κ log 2), so the sum is finite.

Proof (the contour argument of `MertensRH`, with the line crossing the pole of the Mellin kernel).
* Perron (`perron_bounded`): with M̃ the Mellin transform of S, 1 < σ ≤ 2 and |a_n| ≤ 1,
  ∫ (∑ a_n n^{−s}) M̃(s) N^s dt = 2π ∑ a_n S(n/N) on s = σ + it (swap sum and integral, then
  Mathlib's Mellin inversion at x = n/N). With a_n = μ(n) n^{−w} the Dirichlet series is
  1/ζ(w + s) (`tsum_tw`).
* Shift (`vertical_shift_pole`, PNT+'s `ResidueTheoremOnRectangleWithSimplePole` plus decay on
  horizontal segments): M̃(z) = 𝓜ν(κz)/z (PNT+'s `MellinOfSmooth1a`) with 𝓜ν entire, so
  F(z) = H(z)/z, H(z) = 𝓜ν(κz) N^z G(w + z) (G = 1/ζ, holomorphic for Re > 1/2 under RH), has
  one simple pole in −ε/2 ≤ Re z ≤ 5/4, at z = 0, with residue H(0) = 𝓜ν(0) G(w) = 1/ζ(w).
* Bound (`H_div_bound`): on the strip, |N^z| = N^{Re z}, |G(w + z)| ≤ C(1 + |t + y|)^{1/8}
  (`MertensRH.G_bound`) and |𝓜ν(κz)| ≤ C/(κ|z|) (integration by parts, PNT+'s
  `MellinOfPsi_aux`); on Re z = −ε/2 this integrates to C N^{−ε/2}(1 + |t|)^{1/8}.
-/
import LeanClassics.MertensRH

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Nyman.Smooth

local notation "𝓜" => mellin

/-! ### 1. Moving a vertical line across a simple pole at 0 -/

lemma vertical_shift_pole {f g : ℂ → ℂ} {a b : ℝ} {R : ℂ} (ha0 : a < 0) (hb0 : 0 < b)
    (hg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ g s)
    (hfg : ∀ s : ℂ, s ≠ 0 → a ≤ s.re → s.re ≤ b → f s = g s + R / s)
    (ha : Integrable (fun t : ℝ => f (a + t * I)))
    (hb : Integrable (fun t : ℝ => f (b + t * I)))
    (hdecay : ∀ η > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| → ∀ σ ∈ Icc a b, ‖f (σ + T * I)‖ ≤ η) :
    (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) = 2 * π * R := by
  have hab : a ≤ b := by linarith
  have hrect : ∀ T : ℝ, 0 < T →
      I * ((∫ t in (-T)..T, f (b + t * I)) - ∫ t in (-T)..T, f (a + t * I)) =
        2 * π * I * R - HIntegral f a b (-T) + HIntegral f a b T := by
    intro T hT
    have hz1 : ((a : ℂ) - T * I).re = a := by simp
    have hz2 : ((a : ℂ) - T * I).im = -T := by simp
    have hw1 : ((b : ℂ) + T * I).re = b := by simp
    have hw2 : ((b : ℂ) + T * I).im = T := by simp
    have hmemR : ∀ s ∈ Rectangle ((a : ℂ) - T * I) ((b : ℂ) + T * I), a ≤ s.re ∧ s.re ≤ b := by
      intro s hs
      have h1 : s.re ∈ Set.uIcc ((a : ℂ) - T * I).re ((b : ℂ) + T * I).re := hs.1
      rw [hz1, hw1, Set.uIcc_of_le hab] at h1
      exact ⟨h1.1, h1.2⟩
    have h0 := ResidueTheoremOnRectangleWithSimplePole (f := f) (g := g) (p := 0) (A := R)
      (z := (a : ℂ) - T * I) (w := (b : ℂ) + T * I) (by rw [hz1, hw1]; exact hab)
      (by rw [hz2, hw2]; linarith)
      (by
        rw [rectangle_mem_nhds_iff, hz1, hw1, hz2, hw2, Set.uIoo_of_le hab,
          Set.uIoo_of_le (by linarith)]
        simp only [mem_reProdIm, Complex.zero_re, Complex.zero_im, mem_Ioo]
        exact ⟨⟨ha0, hb0⟩, ⟨by linarith, hT⟩⟩)
      (fun s hs => (hg s (hmemR s hs).1 (hmemR s hs).2).differentiableWithinAt)
      (by
        intro s hs
        have hs0 : s ≠ 0 := hs.2
        have hm := hmemR s hs.1
        simp only [Pi.sub_apply, sub_zero]
        rw [hfg s hs0 hm.1 hm.2]; ring)
    unfold RectangleIntegral' RectangleIntegral at h0
    rw [hz1, hz2, hw1, hw2] at h0
    simp only [VIntegral, smul_eq_mul] at h0
    have h2 : (2 * ↑π * I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp at h0
    simp only [show ∀ y : ℝ, I * (y : ℂ) = y * I from fun y => mul_comm _ _] at h0
    linear_combination h0
  have hlim : Tendsto (fun T : ℝ => I * ((∫ t in (-T)..T, f (b + t * I)) -
      ∫ t in (-T)..T, f (a + t * I))) atTop
      (𝓝 (I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)))) :=
    ((intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id)).const_mul I
  have hsmall : ∀ η > 0, ‖I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)) -
      2 * π * I * R‖ ≤ 2 * (η * (b - a)) := by
    intro η hη
    obtain ⟨T₀, hT₀⟩ := hdecay η hη
    refine le_of_tendsto (hlim.sub_const (2 * π * I * R)).norm ?_
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
    have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
    rw [hrect T hT0]
    have hH : ∀ T' : ℝ, T₀ ≤ |T'| → ‖HIntegral f a b T'‖ ≤ η * (b - a) := by
      intro T' hT'
      unfold HIntegral
      have hpt : ∀ x ∈ Set.uIoc a b, ‖f (x + T' * I)‖ ≤ η := by
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        exact hT₀ T' hT' x ⟨hx.1.le, hx.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      rw [abs_of_nonneg (by linarith)]
    have hTabs : T₀ ≤ |T| := le_trans (le_max_left _ _) (hT.trans (le_abs_self T))
    have hTabs' : T₀ ≤ |-T| := by rwa [abs_neg]
    calc ‖2 * π * I * R - HIntegral f a b (-T) + HIntegral f a b T - 2 * π * I * R‖
        = ‖HIntegral f a b T - HIntegral f a b (-T)‖ := by ring_nf
      _ ≤ ‖HIntegral f a b T‖ + ‖HIntegral f a b (-T)‖ := norm_sub_le _ _
      _ ≤ η * (b - a) + η * (b - a) := add_le_add (hH T hTabs) (hH (-T) hTabs')
      _ = 2 * (η * (b - a)) := by ring
  set x := ‖I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)) - 2 * π * I * R‖ with hx
  have hx0 : x = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    have := hsmall (x / (4 * (b - a + 1))) (by positivity)
    have e : 2 * (x / (4 * (b - a + 1)) * (b - a)) ≤ x / 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [hx, norm_eq_zero, sub_eq_zero] at hx0
  have hI : I ≠ 0 := Complex.I_ne_zero
  have : I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)) = I * (2 * π * R) := by
    rw [hx0]; ring
  exact mul_left_cancel₀ hI this

/-! ### 2. The Mellin transform of the bump ν -/

lemma rpow_le_four {x r : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (hr0 : -2 ≤ r) (hr1 : r ≤ 2) :
    x ^ r ≤ 4 := by
  have hx0 : 0 < x := by linarith [hx.1]
  rcases le_total 1 x with h1 | h1
  · calc x ^ r ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hr1
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow hx0.le hx.2 (by norm_num)
      _ = 4 := by norm_num
  · calc x ^ r ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 h1 hr0
      _ = (x ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx0.le _
      _ ≤ ((1 / 2 : ℝ) ^ (2 : ℝ))⁻¹ := by
          gcongr
          exact hx.1
      _ = 4 := by norm_num

variable {ν : ℝ → ℝ}

lemma support_ofReal_subset (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x : ℝ => (ν x : ℂ)).support ⊆ Icc (1 / 2) 2 := by
  intro x hx; apply suppν; intro h; apply hx; simp [h]

/-- The Mellin transform of ν is entire. -/
lemma mellin_nu_differentiableAt (hν : Continuous ν) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (u : ℂ) : DifferentiableAt ℂ (𝓜 (fun x ↦ (ν x : ℂ))) u := by
  have hsupp := support_ofReal_subset suppν
  refine mellin_differentiableAt_of_isBigO_rpow (a := u.re + 1) (b := u.re - 1)
    ((continuous_ofReal.comp hν).locallyIntegrable.locallyIntegrableOn _)
    ((Filter.BigO_zero_atTop_of_support_in_Icc _ hsupp).trans (Asymptotics.isBigO_zero _ _))
    (by linarith)
    ((Filter.BigO_zero_atZero_of_support_in_Icc _ (by norm_num) hsupp).trans
      (Asymptotics.isBigO_zero _ _))
    (by linarith)

/-- A bounded function supported in `[1/2, 2]`, times `x^r` with `|r| ≤ 2`, integrates over
`(0, ∞)` to at most `6M`. -/
lemma norm_integral_le_six {h : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Ioi (0 : ℝ), ‖h x‖ ≤ (Icc (1 / 2 : ℝ) 2).indicator (fun _ => 4 * M) x) :
    ‖∫ x in Ioi (0 : ℝ), h x‖ ≤ 6 * M := by
  have hint : Integrable ((Icc (1 / 2 : ℝ) 2).indicator (fun _ => 4 * M)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_of_norm_le hint.integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))).trans ?_
  refine (setIntegral_le_integral hint (Eventually.of_forall fun x =>
    indicator_nonneg (fun _ _ => by positivity) x)).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
  norm_num
  linarith

/-- On `−1 ≤ Re s ≤ 2`: `|𝓜ν(s)| ≤ C` and `|s| |𝓜ν(s)| ≤ C`. -/
lemma mellin_nu_bounds (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C ∧ ‖s‖ * ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C := by
  have hν : Continuous ν := diffν.continuous
  have hcs : HasCompactSupport ν := HasCompactSupport.intro isCompact_Icc fun x hx => by
    by_contra h; exact hx (suppν h)
  obtain ⟨M₀, hM₀⟩ := hν.bounded_above_of_compact_support hcs
  have hdsupp : (deriv ν).support ⊆ Icc (1 / 2) 2 := Function.support_deriv_subset_Icc suppν
  have hdcs : HasCompactSupport (deriv ν) := HasCompactSupport.intro isCompact_Icc fun x hx => by
    by_contra h; exact hx (hdsupp h)
  obtain ⟨M₁, hM₁⟩ := (diffν.continuous_deriv le_rfl).bounded_above_of_compact_support hdcs
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  refine ⟨6 * max M₀ M₁, by positivity, fun s hs0 hs1 => ⟨?_, ?_⟩⟩
  · rw [mellin]
    refine norm_integral_le_six (le_max_of_le_left hM₀0) fun x hx => ?_
    by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
    · rw [indicator_of_mem hxI, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have h4 := rpow_le_four hxI (r := (s - 1).re) (by simp; linarith) (by simp; linarith)
      have hn : ‖((ν x : ℝ) : ℂ)‖ ≤ max M₀ M₁ := by
        rw [Complex.norm_real]; exact (hM₀ x).trans (le_max_left _ _)
      calc x ^ (s - 1).re * ‖((ν x : ℝ) : ℂ)‖ ≤ 4 * max M₀ M₁ :=
            mul_le_mul h4 hn (norm_nonneg _) (by norm_num)
        _ = _ := rfl
    · have : ν x = 0 := by by_contra h; exact hxI (suppν h)
      rw [indicator_of_notMem hxI, this]; simp
  · rcases eq_or_ne s 0 with rfl | hs
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (by norm_num) (le_max_of_le_left hM₀0)
    have key := MellinOfPsi_aux diffν suppν hs
    have hm : 𝓜 (fun x ↦ (ν x : ℂ)) s = ∫ x in Ioi (0 : ℝ), (ν x) * (x : ℂ) ^ (s - 1) := by
      rw [mellin]; congr 1; ext x; rw [smul_eq_mul, mul_comm]
    rw [hm, key, norm_mul, norm_neg, norm_div, norm_one, ← mul_assoc, mul_one_div_cancel
      (norm_ne_zero_iff.mpr hs), one_mul]
    refine norm_integral_le_six (le_max_of_le_left hM₀0) fun x hx => ?_
    by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
    · rw [indicator_of_mem hxI, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have h4 := rpow_le_four hxI (r := s.re) (by linarith) hs1
      have hn : ‖((deriv ν x : ℝ) : ℂ)‖ ≤ max M₀ M₁ := by
        rw [Complex.norm_real]; exact (hM₁ x).trans (le_max_right _ _)
      calc ‖((deriv ν x : ℝ) : ℂ)‖ * x ^ s.re ≤ max M₀ M₁ * 4 :=
            mul_le_mul hn h4 (Real.rpow_nonneg hx.le _) (le_max_of_le_left hM₀0)
        _ = 4 * max M₀ M₁ := by ring
    · have : deriv ν x = 0 := by by_contra h; exact hxI (hdsupp h)
      rw [indicator_of_notMem hxI, this]; simp

/-! ### 3. Perron's formula for bounded coefficients -/

lemma line_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- For `1 < σ ≤ 2` and coefficients with `a 0 = 0`, `‖a n‖ ≤ 1`:
`∫ (∑ a n n^{−s}) M̃(s) N^s dt = 2π ∑ a n Smooth1(n/N)` on the line `s = σ + it`. -/
theorem perron_bounded {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t : ℝ, (∑' n : ℕ, a n / (n : ℂ) ^ ((σ : ℂ) + t * I)) *
        𝓜 (fun x ↦ (Smooth1 ν κ x : ℂ)) (σ + t * I) * (N : ℂ) ^ ((σ : ℂ) + t * I)) =
      2 * π * ∑' n : ℕ, a n * (Smooth1 ν κ (n / N) : ℂ) := by
  set F : ℝ → ℂ := fun t => 𝓜 (fun x ↦ (Smooth1 ν κ x : ℂ)) (σ + t * I) with hFdef
  have hF : Integrable F :=
    SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one hκ hκ1 hσ hσ2
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + t * I)
      (Smooth1MellinDifferentiable diffν suppν ⟨hκ, hκ1⟩ νpos mass_one
        (by simp; linarith)).continuousAt hc
  set term : ℕ → ℝ → ℂ := fun n t =>
    a n / (n : ℂ) ^ ((σ : ℂ) + t * I) * F t * (N : ℂ) ^ ((σ : ℂ) + t * I) with hterm
  have hnorm : ∀ n t, ‖term n t‖ ≤ ((n : ℝ) ^ σ)⁻¹ * N ^ σ * ‖F t‖ := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hterm, ha0]; positivity
    simp only [hterm, norm_mul, norm_div, norm_natCast_cpow_of_pos hn,
      Complex.norm_cpow_eq_rpow_re_of_pos hN]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    have h1 := ha n
    have : 0 < (n : ℝ) ^ σ := by positivity
    rw [div_eq_mul_inv]
    calc ‖a n‖ * ((n : ℝ) ^ σ)⁻¹ * ‖F t‖ * N ^ σ ≤ 1 * ((n : ℝ) ^ σ)⁻¹ * ‖F t‖ * N ^ σ := by
          gcongr
      _ = _ := by ring
  have hmeas : ∀ n, AEStronglyMeasurable (term n) := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    simp only [hterm]
    exact ((measurable_const.div (measurable_const.pow (by fun_prop))).mul
      hFc.measurable).mul (measurable_const.pow (by fun_prop))
  have hint : ∀ n, Integrable (term n) := fun n =>
    (hF.norm.const_mul (((n : ℝ) ^ σ)⁻¹ * N ^ σ)).mono' (hmeas n)
      (ae_of_all _ fun t => hnorm n t)
  have hsum : Summable fun n => ∫ t, ‖term n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => ?_) ((Real.summable_nat_rpow_inv.mpr hσ).mul_right (N ^ σ * ∫ t, ‖F t‖))
    calc ∫ t, ‖term n t‖ ≤ ∫ t, ((n : ℝ) ^ σ)⁻¹ * N ^ σ * ‖F t‖ :=
          integral_mono (hint n).norm (hF.norm.const_mul _) (hnorm n)
      _ = ((n : ℝ) ^ σ)⁻¹ * (N ^ σ * ∫ t, ‖F t‖) := by rw [integral_const_mul]; ring
  have hper : ∀ n, ∫ t, term n t = 2 * π * (a n * (Smooth1 ν κ (n / N) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hterm, ha0]
    have hx : 0 < (n : ℝ) / N := by positivity
    have hinv := mellinInv_mellin_eq σ (fun x ↦ (Smooth1 ν κ x : ℂ)) hx
      (Smooth1MellinConvergent diffν suppν ⟨hκ, hκ1⟩ νpos mass_one (by simp; linarith)) hF
      ((Smooth1ContinuousAt diffν νpos suppν hκ hx).ofReal)
    simp only [mellinInv, smul_eq_mul] at hinv
    have hpt : ∀ t : ℝ, term n t = a n * ((((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) * F t) := by
      intro t
      have hn0 : (n : ℂ) ^ ((σ : ℂ) + t * I) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn.ne'))
      rw [cpow_neg, ofReal_div, div_cpow_ofReal_nonneg (by positivity) hN.le]
      simp only [hterm, ofReal_natCast]
      field_simp
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
    have h2 : (∫ t : ℝ, (((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) * F t) =
        2 * π * (Smooth1 ν κ (n / N) : ℂ) := by
      rw [← hinv, Complex.real_smul, ← mul_assoc]
      have h3 : (2 * (π : ℂ)) * ((1 / (2 * π) : ℝ) : ℂ) = 1 := by
        push_cast; field_simp
      rw [h3, one_mul]
    rw [h2]; ring
  calc (∫ t : ℝ, (∑' n : ℕ, a n / (n : ℂ) ^ ((σ : ℂ) + t * I)) * F t *
          (N : ℂ) ^ ((σ : ℂ) + t * I)) = ∫ t, ∑' n, term n t := by
        congr 1; ext t; rw [← tsum_mul_right, ← tsum_mul_right]
    _ = ∑' n, ∫ t, term n t := (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = _ := by simp_rw [hper]; rw [tsum_mul_left]

/-! ### 4. The twisted coefficients and the integrand -/

/-- The twisted Möbius coefficients `μ(n) n^{−w}`. -/
def tw (w : ℂ) (n : ℕ) : ℂ := (μ n : ℂ) * (n : ℂ) ^ (-w)

lemma tw_zero (w : ℂ) : tw w 0 = 0 := by simp [tw]

lemma norm_tw_le {w : ℂ} (hw : 0 ≤ w.re) (n : ℕ) : ‖tw w n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tw]
  rw [tw, norm_mul, norm_natCast_cpow_of_pos hn]
  have h1 : ‖(μ n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : (n : ℝ) ^ (-w).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by simp; linarith)
  calc ‖(μ n : ℂ)‖ * (n : ℝ) ^ (-w).re ≤ 1 * 1 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

lemma tsum_tw {w z : ℂ} (hwz : 1 < (w + z).re) :
    ∑' n : ℕ, tw w n / (n : ℂ) ^ z = (riemannZeta (w + z))⁻¹ := by
  rw [MertensRH.inv_zeta_eq_tsum hwz]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tw]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [tw, cpow_add _ _ hn0, cpow_neg]
  have h1 : (n : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  have h2 : (n : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  field_simp

lemma mellin_nu_zero (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    𝓜 (fun x ↦ (ν x : ℂ)) 0 = 1 := by
  rw [mellin]
  have : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ ((0 : ℂ) - 1) • (ν x : ℂ) = ((ν x / x : ℝ) : ℂ) := by
    intro x _
    rw [zero_sub, cpow_neg_one, smul_eq_mul]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_complex_ofReal, mass_one]
  simp

/-- `H(z) = 𝓜ν(κz) N^z G(w + z)`, holomorphic on `Re z > 1/2 − Re w` under RH. -/
def H (ν : ℝ → ℝ) (κ N : ℝ) (w z : ℂ) : ℂ :=
  𝓜 (fun x ↦ (ν x : ℂ)) (κ * z) * (N : ℂ) ^ z * MertensRH.G (w + z)

lemma H_differentiableAt (hRH : RiemannHypothesis) (hν : Continuous ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ N : ℝ} (hN : 0 < N) {w z : ℂ}
    (hz : 1 / 2 < (w + z).re) : DifferentiableAt ℂ (H ν κ N w) z := by
  unfold H
  refine ((mellin_nu_differentiableAt hν suppν _).comp z
    ((differentiableAt_id).const_mul _) |>.mul ?_).mul ?_
  · exact (differentiableAt_id (x := z)).const_cpow (Or.inl (by exact_mod_cast hN.ne'))
  · exact (MertensRH.G_differentiableAt hRH hz).comp z ((differentiableAt_id).const_add w)

lemma H_zero (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) (κ N : ℝ) {w : ℂ} (hw : w ≠ 1) :
    H ν κ N w 0 = (riemannZeta w)⁻¹ := by
  simp [H, mellin_nu_zero mass_one, MertensRH.G_eq hw]

/-- On `Re z > 0` with `Re (w + z) > 1`, `H(z)/z` is the Perron integrand. -/
lemma H_div_eq (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ N : ℝ}
    (hκ : 0 < κ) {w z : ℂ} (hz : 0 < z.re) (hwz : 1 < (w + z).re) :
    H ν κ N w z / z = (riemannZeta (w + z))⁻¹ * 𝓜 (fun x ↦ (Smooth1 ν κ x : ℂ)) z *
      (N : ℂ) ^ z := by
  have hne : w + z ≠ 1 := by intro h; rw [h] at hwz; simp at hwz
  rw [MellinOfSmooth1a diffν suppν hκ hz, H, MertensRH.G_eq hne]
  ring

/-! ### 5. Bounds in the strip `−ε/2 ≤ Re z ≤ 5/4` -/

/-- The line `Re w = 1/2 + ε`. -/
abbrev wε (ε τ : ℝ) : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + τ * I

lemma one_add_abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (u v : ℝ) :
    (1 + |u + v|) ^ p ≤ (1 + |u|) ^ p * (1 + |v|) ^ p := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  nlinarith [abs_add_le u v, abs_nonneg u, abs_nonneg v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]

lemma H_div_bound (hRH : RiemannHypothesis) (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 0 < N → ∀ τ : ℝ, ∀ z : ℂ, -(ε / 2) ≤ z.re → z.re ≤ 5 / 4 →
      z ≠ 0 → ‖H ν κ N (wε ε τ) z / z‖ ≤
        K * N ^ z.re * (1 + |τ|) ^ (1 / 8 : ℝ) * ((1 + |z.im|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := mellin_nu_bounds diffν suppν
  obtain ⟨CG, hCG0, hG⟩ := MertensRH.G_bound hRH (δ := ε / 4) (by positivity) (by linarith)
    (η := 1 / 8) (by norm_num)
  refine ⟨C / κ * CG, by positivity, fun N hN τ z h1 h2 hz => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : ((κ : ℂ) * z).re = κ * z.re := by simp
  obtain ⟨-, hM⟩ := hC ((κ : ℂ) * z) (by rw [hre]; nlinarith) (by rw [hre]; nlinarith)
  have hκz : ‖(κ : ℂ) * z‖ = κ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  rw [hκz] at hM
  have hM' : ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ ≤ C / κ / ‖z‖ := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have hwz : wε ε τ + z = ((1 / 2 + ε + z.re : ℝ) : ℂ) + ((τ + z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hGb := hG (1 / 2 + ε + z.re) (τ + z.im) (by linarith) (by linarith)
  rw [← hwz] at hGb
  have hsplit := one_add_abs_add_rpow_le (p := 1 / 8) (by norm_num) τ z.im
  have hNz : ‖(N : ℂ) ^ z‖ = N ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hN z
  unfold H
  rw [norm_div, norm_mul, norm_mul, hNz]
  have hG' : ‖MertensRH.G (wε ε τ + z)‖ ≤
      CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ)) :=
    hGb.trans (mul_le_mul_of_nonneg_left hsplit hCG0)
  calc ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ * N ^ z.re * ‖MertensRH.G (wε ε τ + z)‖ / ‖z‖
      ≤ C / κ / ‖z‖ * N ^ z.re *
          (CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ))) / ‖z‖ := by
        gcongr
    _ = _ := by field_simp

lemma line_weight {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (y : ℝ) :
    (1 + |y|) ^ (1 / 8 : ℝ) / ‖(σ₀ : ℂ) + y * I‖ ^ 2 ≤
      4 / (min |σ₀| 1) ^ 2 * (1 + |y|) ^ (-(15 / 8 : ℝ)) := by
  set z : ℂ := σ₀ + y * I
  set m := min |σ₀| 1
  have hm0 : 0 < m := lt_min (abs_pos.mpr hσ₀) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hy : |y| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z; simpa [z] using this
  have hσ : |σ₀| ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z; simpa [z] using this
  have hmz : m * (1 + |y|) / 2 ≤ ‖z‖ := by
    have : m ≤ |σ₀| := min_le_left _ _
    nlinarith [abs_nonneg y]
  have hu : 0 < 1 + |y| := by positivity
  have hpos : 0 < m * (1 + |y|) / 2 := by positivity
  calc (1 + |y|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2 ≤ (1 + |y|) ^ (1 / 8 : ℝ) / (m * (1 + |y|) / 2) ^ 2 := by
        gcongr
    _ = 4 / m ^ 2 * ((1 + |y|) ^ (1 / 8 : ℝ) / (1 + |y|) ^ (2 : ℝ)) := by
        rw [Real.rpow_two]; field_simp; ring
    _ = 4 / m ^ 2 * (1 + |y|) ^ (-(15 / 8 : ℝ)) := by
        rw [← Real.rpow_sub hu]; norm_num

lemma decay_aux {B T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ |T|) {z : ℂ} (hz : |T| ≤ ‖z‖) :
    B * ((1 + |T|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2) ≤ 2 * B / |T| := by
  have hT0 : 0 < |T| := by linarith
  have h1 : (1 + |T|) ^ (1 / 8 : ℝ) ≤ 2 * |T| := by
    calc (1 + |T|) ^ (1 / 8 : ℝ) ≤ (1 + |T|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ 2 * |T| := by rw [Real.rpow_one]; linarith
  have h2 : |T| ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hT0.le hz 2
  calc B * ((1 + |T|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2) ≤ B * (2 * |T| / |T| ^ 2) := by
        gcongr
    _ = 2 * B / |T| := by field_simp

/-! ### 6. The approximation theorem -/

/-- **Under RH, smoothed Möbius sums approximate `1/ζ` on `Re w = 1/2 + ε`**:
`|∑ μ(n) n^{−w} S(n/N) − 1/ζ(w)| ≤ C N^{−ε/2} (1 + |τ|)^{1/8}` for `w = 1/2 + ε + iτ`, `N ≥ 1`. -/
theorem smoothed_inv_zeta (hRH : RiemannHypothesis) (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wε ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (wε ε τ))⁻¹‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := H_div_bound hRH diffν suppν hκ hκ1 hε hε4
  set a : ℝ := -(ε / 2) with ha
  have ha0 : a < 0 := by rw [ha]; linarith
  set m : ℝ := min |a| 1 with hm
  have hm0 : 0 < m := lt_min (abs_pos.mpr ha0.ne) one_pos
  have hJint : Integrable (fun y : ℝ => (1 + |y|) ^ (-(15 / 8 : ℝ))) := by
    have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(15 / 8 : ℝ))) :=
      integrable_one_add_norm (by simp; norm_num)
    simpa [Real.norm_eq_abs] using this
  set J : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(15 / 8 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  refine ⟨K * (4 / m ^ 2) * J / (2 * π), by positivity, fun N hN τ => ?_⟩
  have hN0 : 0 < N := by linarith
  set w : ℂ := wε ε τ with hw
  have hwre : w.re = 1 / 2 + ε := by simp [hw]
  have hw1 : w ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hwre] at this; simp at this; linarith
  set f : ℂ → ℂ := fun z => H ν κ N w z / z with hf
  have hHd : ∀ z : ℂ, -(3 / 4 * ε) < z.re → DifferentiableAt ℂ (H ν κ N w) z := fun z hz =>
    H_differentiableAt hRH diffν.continuous suppν hN0 (by simp [hwre]; linarith)
  -- the integrand on a vertical line in the strip, away from 0
  have hline : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 → ∀ y : ℝ,
      ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / (min |σ₀| 1) ^ 2) *
        (1 + |y|) ^ (-(15 / 8 : ℝ)) := by
    intro σ₀ hσ₀ h1 h2 y
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hb := hK N hN0 τ (σ₀ + y * I) (by simpa using h1) (by simpa using h2) hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hb
    calc ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          ((1 + |y|) ^ (1 / 8 : ℝ) / ‖(σ₀ : ℂ) + y * I‖ ^ 2) := hb
      _ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          (4 / (min |σ₀| 1) ^ 2 * (1 + |y|) ^ (-(15 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (line_weight hσ₀ y) (by positivity)
      _ = _ := by ring
  have hcont : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → Continuous (fun y : ℝ => f (σ₀ + y * I)) := by
    intro σ₀ hσ₀ h1
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hc : ContinuousAt (fun y : ℝ => (σ₀ : ℂ) + y * I) y := by fun_prop
    refine ContinuousAt.comp (f := fun y : ℝ => (σ₀ : ℂ) + y * I) (g := f) ?_ hc
    exact ((hHd _ (by simp; linarith)).div differentiableAt_id hz).continuousAt
  have hint : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 →
      Integrable (fun y : ℝ => f (σ₀ + y * I)) := fun σ₀ hσ₀ h1 h2 =>
    (hJint.const_mul _).mono' (hcont σ₀ hσ₀ h1).aestronglyMeasurable
      (ae_of_all _ (hline σ₀ hσ₀ h1 h2))
  -- the shift across the pole at 0
  set U : Set ℂ := {z : ℂ | -(3 / 4 * ε) < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU0 : (0 : ℂ) ∈ U := by simp [hU]; linarith
  have hdsl : DifferentiableOn ℂ (dslope (H ν κ N w) 0) U :=
    (differentiableOn_dslope (hUo.mem_nhds hU0)).mpr fun z hz =>
      (hHd z hz).differentiableWithinAt
  have hshift := vertical_shift_pole (f := f) (g := dslope (H ν κ N w) 0) (a := a) (b := 5 / 4)
    (R := H ν κ N w 0) ha0 (by norm_num)
    (fun s h1 _ => hdsl.differentiableAt (hUo.mem_nhds (by simp [hU]; linarith)))
    (fun s hs _ _ => by
      rw [hf, dslope_of_ne _ hs, slope_def_field, sub_zero]
      field_simp; ring)
    (hint a ha0.ne le_rfl (by linarith)) (hint (5 / 4) (by norm_num) (by linarith) le_rfl)
    (by
      intro η hη
      set B : ℝ := K * N ^ (5 / 4 : ℝ) * (1 + |τ|) ^ (1 / 8 : ℝ) with hB
      have hB0 : 0 ≤ B := by positivity
      refine ⟨max 1 (2 * B / η), fun T hT σ hσ => ?_⟩
      have hT1 : 1 ≤ |T| := (le_max_left _ _).trans hT
      have hz : (σ : ℂ) + T * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; norm_num at hT1
      have hb := hK N hN0 τ (σ + T * I) (by simpa using hσ.1) (by simpa using hσ.2) hz
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hb
      have hzT : |T| ≤ ‖(σ : ℂ) + T * I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + T * I); simpa using this
      have hNσ : N ^ σ ≤ N ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hσ.2
      have hT0 : 0 < |T| := by linarith
      calc ‖f (σ + T * I)‖ ≤ K * N ^ σ * (1 + |τ|) ^ (1 / 8 : ℝ) *
            ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := hb
        _ ≤ B * ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := by
            rw [hB]; gcongr
        _ ≤ 2 * B / |T| := decay_aux hB0 hT1 hzT
        _ ≤ η := by
            rw [div_le_iff₀ hT0]
            have := (le_max_right _ _).trans hT
            rw [div_le_iff₀ hη] at this
            linarith)
  -- the right line is Perron's integral
  have hper := perron_bounded diffν νpos suppν mass_one hκ hκ1 hN0 (σ := 5 / 4) (by norm_num)
    (by norm_num) (a := tw w) (tw_zero w) (norm_tw_le (by rw [hwre]; linarith))
  have hright : (∫ t : ℝ, f ((5 / 4 : ℝ) + t * I)) =
      2 * π * ∑' n : ℕ, tw w n * (Smooth1 ν κ (n / N) : ℂ) := by
    rw [← hper]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hre : 0 < ((5 / 4 : ℝ) + t * I : ℂ).re := by simp
    have hwz : 1 < (w + ((5 / 4 : ℝ) + t * I)).re := by simp [hwre]; linarith
    simp only [hf]
    rw [H_div_eq diffν suppν hκ hre hwz, tsum_tw hwz]
  rw [hright, H_zero mass_one κ N hw1] at hshift
  -- conclude
  have hsum : (∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-w) * (Smooth1 ν κ (n / N) : ℂ)) =
      ∑' n : ℕ, tw w n * (Smooth1 ν κ (n / N) : ℂ) := rfl
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have key : (∑' n : ℕ, tw w n * (Smooth1 ν κ (n / N) : ℂ)) - (riemannZeta w)⁻¹ =
      (∫ t : ℝ, f (a + t * I)) / (2 * π) := by
    rw [eq_div_iff hpi]; linear_combination hshift
  have hleft : ‖∫ t : ℝ, f (a + t * I)‖ ≤ K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := by
    rw [hJ, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hJint.const_mul _)
      (ae_of_all _ (hline a ha0.ne le_rfl (by linarith)))
  have hpin : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hsum, key, norm_div, hpin, div_le_iff₀ (by positivity)]
  calc ‖∫ t : ℝ, f (a + t * I)‖ ≤ K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := hleft
    _ = K * (4 / m ^ 2) * J / (2 * π) * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) * (2 * π) := by
        rw [ha]; field_simp

end LeanClassics.Nyman.Smooth
