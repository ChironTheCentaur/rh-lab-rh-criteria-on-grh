/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeilLaplace.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import Mathlib

/-!
# A uniqueness theorem for bounded exponential sums (Laplace transform)

`exp_sum_coeff_eq_zero`: let `Φ(t) = Σ_i a_i e^{p_i t}` with `Σ ‖a_i‖ < ∞`, distinct exponents `p_i`,
`|Re p_i| ≤ 1/2`, and only finitely many `p_i` in every unit disc. If `Φ` is bounded on `[0, ∞)`, then
`a_i = 0` whenever `Re p_i > 0`.

Proof: the Laplace transform `L(s) = ∫_0^∞ Φ(t) e^{−st} dt` is holomorphic on `Re s > 0` (boundedness), and for
`Re s > 1/2` it equals `G(s) = Σ_i a_i / (s − p_i)`, which is holomorphic off `{p_i}`. The right half-plane minus the
countable pole set is preconnected, so `L = G` there; near a pole `p_{i₀}` with `Re p_{i₀} > 0`,
`(s − p_{i₀}) L(s) → 0` while `(s − p_{i₀}) G(s) → a_{i₀}`.

This is the analytic engine of the converse of Weil's criterion (`LeanClassics.WeilConverse`).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set Metric

namespace LeanClassics.Weil

/-! ### Laplace transform of a bounded continuous function -/

/-- `L(s) = ∫_0^∞ Φ(t) e^{−st} dt`. -/
def laplace (Φ : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), Φ t * cexp (-s * t)

lemma norm_cexp_neg_mul (s : ℂ) (t : ℝ) : ‖cexp (-s * t)‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp]; simp

lemma integrableOn_laplace {Φ : ℝ → ℂ} {B : ℝ} (hΦ : Continuous Φ) (hB : ∀ t, 0 ≤ t → ‖Φ t‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) : IntegrableOn (fun t : ℝ => Φ t * cexp (-s * t)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hs).const_mul B) ?_ ?_
  · exact (hΦ.mul (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_cexp_neg_mul]
    exact mul_le_mul_of_nonneg_right (hB t (le_of_lt ht)) (Real.exp_pos _).le

/-- The Laplace transform of a continuous function bounded on `[0, ∞)` is holomorphic on `Re s > 0`. -/
theorem differentiableAt_laplace {Φ : ℝ → ℂ} {B : ℝ} (hΦ : Continuous Φ)
    (hB : ∀ t, 0 ≤ t → ‖Φ t‖ ≤ B) {s₁ : ℂ} (hs₁ : 0 < s₁.re) :
    DifferentiableAt ℂ (laplace Φ) s₁ := by
  set σ := s₁.re with hσ
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 le_rfl)
  have hball : ∀ s ∈ ball s₁ (σ / 2), σ / 2 < s.re := by
    intro s hs
    have h1 : |s.re - s₁.re| < σ / 2 := by
      rw [mem_ball, dist_eq_norm] at hs
      calc |s.re - s₁.re| = |(s - s₁).re| := by simp
        _ ≤ ‖s - s₁‖ := Complex.abs_re_le_norm _
        _ < σ / 2 := hs
    rw [abs_lt] at h1
    linarith [h1.1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (s : ℂ) (t : ℝ) => Φ t * cexp (-s * t))
    (F' := fun (s : ℂ) (t : ℝ) => Φ t * (-(t : ℂ) * cexp (-s * t)))
    (x₀ := s₁) (s := ball s₁ (σ / 2))
    (bound := fun t : ℝ => B * (4 / σ) * Real.exp (-(σ / 4) * t))
    (ball_mem_nhds s₁ (by linarith))
    (Eventually.of_forall fun s => (hΦ.mul (by fun_prop)).aestronglyMeasurable)
    (integrableOn_laplace hΦ hB hs₁)
    ((hΦ.mul (by fun_prop)).aestronglyMeasurable) ?_ ?_ ?_
  · exact key.2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht s hs => ?_)
    have ht' : (0 : ℝ) < t := ht
    have hre := hball s hs
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht',
      norm_cexp_neg_mul]
    have h1 : Real.exp (-s.re * t) ≤ Real.exp (-(σ / 2) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : t ≤ (4 / σ) * Real.exp ((σ / 4) * t) := by
      have := Real.add_one_le_exp ((σ / 4) * t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hs₁]
      nlinarith
    have h3 : t * Real.exp (-(σ / 2) * t) ≤ (4 / σ) * Real.exp (-(σ / 4) * t) := by
      have e1 : Real.exp (-(σ / 2) * t) = Real.exp (-(σ / 4) * t) * Real.exp (-(σ / 4) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (σ / 4 * t) * Real.exp (-(σ / 4) * t) = 1 := by
        rw [← Real.exp_add, show σ / 4 * t + -(σ / 4) * t = 0 by ring, Real.exp_zero]
      have hpos := Real.exp_pos (-(σ / 4) * t)
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      calc t * Real.exp (-(σ / 4) * t)
          ≤ (4 / σ * Real.exp (σ / 4 * t)) * Real.exp (-(σ / 4) * t) :=
            mul_le_mul_of_nonneg_right h2 hpos.le
        _ = 4 / σ := by rw [mul_assoc, e2, mul_one]
    calc ‖Φ t‖ * (t * Real.exp (-s.re * t)) ≤ B * (t * Real.exp (-(σ / 2) * t)) := by
          refine mul_le_mul (hB t ht'.le) ?_ (by positivity) hB0
          exact mul_le_mul_of_nonneg_left h1 ht'.le
      _ ≤ B * ((4 / σ) * Real.exp (-(σ / 4) * t)) := mul_le_mul_of_nonneg_left h3 hB0
      _ = B * (4 / σ) * Real.exp (-(σ / 4) * t) := by ring
  · exact ((exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < σ / 4)).const_mul (B * (4 / σ)))
  · refine Eventually.of_forall fun t s _ => ?_
    have : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (t : ℂ))
    have h2 := this.cexp
    simpa [mul_comm, mul_assoc, mul_left_comm] using h2.const_mul (Φ t)

/-! ### Sums of simple poles -/

/-- Isolation: a pole set that is finite in every unit disc and avoids `s₁` stays a fixed distance from a
ball around `s₁`. -/
lemma exists_isolation {ι : Type*} (p : ι → ℂ) (q : ι → Prop) (s₁ : ℂ)
    (hfin : {i | q i ∧ ‖p i - s₁‖ < 1}.Finite) (hne : ∀ i, q i → p i ≠ s₁) :
    ∃ r, 0 < r ∧ ∀ i, q i → ∀ s ∈ ball s₁ r, r ≤ ‖s - p i‖ := by
  set T := p '' {i | q i ∧ ‖p i - s₁‖ < 1}
  have hT : T.Finite := hfin.image p
  have hs₁T : s₁ ∉ T := by
    rintro ⟨i, hi, he⟩
    exact hne i hi.1 he
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl s₁ hs₁T
  refine ⟨min (ε / 2) (1 / 2), by positivity, fun i hi s hs => ?_⟩
  rw [mem_ball, dist_eq_norm] at hs
  have hsub : ‖p i - s₁‖ - ‖s - s₁‖ ≤ ‖s - p i‖ := by
    have h := norm_add_le (p i - s) (s - s₁)
    rw [show p i - s + (s - s₁) = p i - s₁ by ring, norm_sub_rev (p i) s] at h
    linarith
  have hr1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  have hr2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  by_cases hnear : ‖p i - s₁‖ < 1
  · have hmem : p i ∈ T := ⟨i, ⟨hi, hnear⟩, rfl⟩
    have hfar : ε ≤ ‖p i - s₁‖ := by
      by_contra h
      exact hεT (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h) hmem
    linarith
  · have := not_lt.1 hnear
    linarith

/-- A sum of simple poles `Σ a_i / (s − p_i)` (absolutely summable weights, poles finite in every unit disc and
off `s₁` whenever `a_i ≠ 0`) is analytic at `s₁`. -/
theorem analyticAt_tsum_div {ι : Type*} (p a : ι → ℂ) (q : ι → Prop) (s₁ : ℂ)
    (ha : Summable fun i => ‖a i‖) (hq : ∀ i, ¬ q i → a i = 0)
    (hfin : {i | q i ∧ ‖p i - s₁‖ < 1}.Finite) (hne : ∀ i, q i → p i ≠ s₁) :
    AnalyticAt ℂ (fun s => ∑' i, a i / (s - p i)) s₁ := by
  obtain ⟨r, hr, hiso⟩ := exists_isolation p q s₁ hfin hne
  refine DifferentiableOn.analyticAt ?_ (ball_mem_nhds s₁ hr)
  refine differentiableOn_tsum_of_summable_norm (u := fun i => ‖a i‖ / r) (ha.div_const r)
    (fun i => ?_) isOpen_ball (fun i w hw => ?_)
  · by_cases hi : q i
    · refine DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id.sub_const _)
        fun w hw => ?_
      have := hiso i hi w hw
      intro h0
      rw [h0, norm_zero] at this
      linarith
    · simp only [hq i hi, zero_div]
      exact differentiableOn_const _
  · by_cases hi : q i
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hiso i hi w hw)
    · rw [hq i hi, zero_div, norm_zero]; positivity

/-! ### The right half-plane minus a countable set is preconnected -/

/-- The homeomorphism `w ↦ e^{Re w} + i Im w` of `ℂ` onto the right half-plane. -/
def toHalfPlane (w : ℂ) : ℂ := ((Real.exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I

lemma toHalfPlane_re (w : ℂ) : (toHalfPlane w).re = Real.exp w.re := by
  simp only [toHalfPlane, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring
lemma toHalfPlane_im (w : ℂ) : (toHalfPlane w).im = w.im := by simp [toHalfPlane]

lemma continuous_toHalfPlane : Continuous toHalfPlane := by
  unfold toHalfPlane; fun_prop

lemma toHalfPlane_injective : Function.Injective toHalfPlane := by
  intro w v h
  apply Complex.ext
  · have := congrArg Complex.re h
    rw [toHalfPlane_re, toHalfPlane_re] at this
    exact Real.exp_injective this
  · have := congrArg Complex.im h
    rwa [toHalfPlane_im, toHalfPlane_im] at this

lemma isPreconnected_halfPlane_diff {P : Set ℂ} (hP : P.Countable) :
    IsPreconnected ({s : ℂ | 0 < s.re} \ P) := by
  have hc : (toHalfPlane ⁻¹' P).Countable := hP.preimage toHalfPlane_injective
  have hconn : IsConnected (toHalfPlane ⁻¹' P)ᶜ :=
    hc.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  have himg : toHalfPlane '' (toHalfPlane ⁻¹' P)ᶜ = {s : ℂ | 0 < s.re} \ P := by
    ext s
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨show 0 < (toHalfPlane w).re by rw [toHalfPlane_re]; exact Real.exp_pos _, hw⟩
    · rintro ⟨hs, hsP⟩
      have hs' : (0 : ℝ) < s.re := hs
      have heq : toHalfPlane ((Real.log s.re : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext
        · rw [toHalfPlane_re]; simp [Real.exp_log hs']
        · rw [toHalfPlane_im]; simp
      refine ⟨(Real.log s.re : ℂ) + (s.im : ℂ) * I, ?_, heq⟩
      show toHalfPlane _ ∉ P
      rw [heq]; exact hsP
  rw [← himg]
  exact hconn.isPreconnected.image _ continuous_toHalfPlane.continuousOn

/-! ### The uniqueness theorem -/

lemma norm_cexp_mul_ofReal (p : ℂ) (t : ℝ) : ‖cexp (p * t)‖ = Real.exp (p.re * t) := by
  rw [Complex.norm_exp]; simp

/-- **Bounded exponential sums have no growing modes.** Let `Φ(t) = Σ_i a_i e^{p_i t}` with `Σ ‖a_i‖ < ∞`,
distinct `p_i`, `|Re p_i| ≤ 1/2` and finitely many `p_i` in each unit disc. If `‖Φ(t)‖ ≤ B` for `t ≥ 0`, then
`a_i = 0` for every `i` with `Re p_i > 0`. -/
theorem exp_sum_coeff_eq_zero {ι : Type*} [Countable ι] (p a : ι → ℂ) (hp : Function.Injective p)
    (hre : ∀ i, |(p i).re| ≤ 1 / 2) (hfin : ∀ s₁ : ℂ, {i | ‖p i - s₁‖ < 1}.Finite)
    (ha : Summable fun i => ‖a i‖) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖∑' i, a i * cexp (p i * t)‖ ≤ B) (i₀ : ι) (hi₀ : 0 < (p i₀).re) :
    a i₀ = 0 := by
  classical
  set Φ : ℝ → ℂ := fun t => ∑' i, a i * cexp (p i * t) with hΦdef
  -- termwise bound
  have hterm : ∀ i (t : ℝ), ‖a i * cexp (p i * t)‖ ≤ ‖a i‖ * Real.exp (|t| / 2) := by
    intro i t
    rw [norm_mul, norm_cexp_mul_ofReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : (p i).re * t ≤ |(p i).re| * |t| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |(p i).re| * |t| ≤ 1 / 2 * |t| := mul_le_mul_of_nonneg_right (hre i) (abs_nonneg _)
    linarith
  -- 1. Φ is continuous
  have hΦc : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hon : ContinuousOn Φ (ball t₀ 1) := by
      refine continuousOn_tsum (u := fun i => ‖a i‖ * Real.exp ((|t₀| + 1) / 2))
        (fun i => by fun_prop) (ha.mul_right _) (fun i t ht => (hterm i t).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    exact hon.continuousAt (ball_mem_nhds t₀ one_pos)
  -- 2. the Laplace transform equals the pole sum for Re s > 1/2
  set G : ℂ → ℂ := fun s => ∑' i, a i / (s - p i) with hGdef
  have hLG : ∀ s : ℂ, 1 / 2 < s.re → laplace Φ s = G s := by
    intro s hs
    have hneg : ∀ i, (p i - s).re < 0 := by
      intro i
      have := (abs_le.1 (hre i)).2
      simp only [sub_re]; linarith
    have hpt : ∀ t : ℝ, Φ t * cexp (-s * t) = ∑' i, a i * cexp ((p i - s) * t) := by
      intro t
      rw [hΦdef, ← tsum_mul_right]
      refine tsum_congr fun i => ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hint : ∀ i, Integrable (fun t : ℝ => a i * cexp ((p i - s) * t)) (volume.restrict (Ioi 0)) :=
      fun i => (integrableOn_exp_mul_complex_Ioi (hneg i) 0).const_mul (a i)
    have hnormint : ∀ i, ∫ t in Ioi (0 : ℝ), ‖a i * cexp ((p i - s) * t)‖
        = ‖a i‖ / (s.re - (p i).re) := by
      intro i
      simp_rw [norm_mul, norm_cexp_mul_ofReal]
      rw [integral_const_mul, integral_exp_mul_Ioi (hneg i) 0]
      simp only [mul_zero, Real.exp_zero, sub_re]
      rw [show s.re - (p i).re = -((p i).re - s.re) by ring, div_neg, neg_div, mul_neg,
        mul_one_div]
    have hsum : Summable fun i => ∫ t in Ioi (0 : ℝ), ‖a i * cexp ((p i - s) * t)‖ := by
      simp_rw [hnormint]
      refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (ha.div_const (s.re - 1 / 2))
      · have := hneg i; simp only [sub_re] at this
        exact div_nonneg (norm_nonneg _) (by linarith)
      · have h1 := (abs_le.1 (hre i)).2
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)
    unfold laplace
    simp_rw [hpt]
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    refine tsum_congr fun i => ?_
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg i) 0]
    have hne : p i - s ≠ 0 := fun h => by have := hneg i; rw [h, zero_re] at this; exact lt_irrefl _ this
    have hne' : s - p i ≠ 0 := fun h => hne (by rw [← neg_sub, h, neg_zero])
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
    ring
  -- 3. the domain V = {Re s > 0} \ {p_i}
  set V : Set ℂ := {s : ℂ | 0 < s.re} \ range p with hVdef
  have hVpre : IsPreconnected V := isPreconnected_halfPlane_diff (countable_range p)
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLan : AnalyticOnNhd ℂ (laplace Φ) V := by
    intro s hs
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun z hz => ?_)
      (hopen.mem_nhds hs.1)
    exact (differentiableAt_laplace hΦc hB hz).differentiableWithinAt
  have hGan : AnalyticOnNhd ℂ G V := by
    intro s hs
    refine analyticAt_tsum_div p a (fun _ => True) s ha (fun i h => absurd trivial h) ?_
      (fun i _ h => hs.2 ⟨i, h⟩)
    simpa using hfin s
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨by simp, ?_⟩
    rintro ⟨i, hi⟩
    have := (abs_le.1 (hre i)).2
    rw [hi] at this; norm_num at this
  have hev : laplace Φ =ᶠ[𝓝 (2 : ℂ)] G := by
    have hmem : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.eventually_of_mem hmem fun s hs => hLG s hs
  have hEq : EqOn (laplace Φ) G V := hLan.eqOn_of_preconnected_of_eventuallyEq hGan hVpre h2V hev
  -- 4. local analysis at the pole s₀ = p i₀
  set s₀ := p i₀ with hs₀
  obtain ⟨r, hr, hiso⟩ := exists_isolation p (fun i => i ≠ i₀) s₀
    ((hfin s₀).subset fun i hi => hi.2) (fun i hi h => hi (hp h))
  set a' : ι → ℂ := fun i => if i = i₀ then 0 else a i with ha'def
  have ha' : Summable fun i => ‖a' i‖ := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) ha
    by_cases h : i = i₀ <;> simp [ha'def, h]
  set G₀ : ℂ → ℂ := fun s => ∑' i, a' i / (s - p i) with hG₀def
  have hG₀an : AnalyticAt ℂ G₀ s₀ :=
    analyticAt_tsum_div p a' (fun i => i ≠ i₀) s₀ ha'
      (fun i hi => by simp only [ne_eq, not_not] at hi; simp [ha'def, hi])
      ((hfin s₀).subset fun i hi => hi.2) (fun i hi h => hi (hp h))
  set r' := min r s₀.re with hr'def
  have hr' : 0 < r' := lt_min hr hi₀
  have hloc : ∀ s ∈ ball s₀ r', s ≠ s₀ →
      (s - s₀) * laplace Φ s = a i₀ + (s - s₀) * G₀ s := by
    intro s hs hne
    have hsr : s ∈ ball s₀ r := ball_subset_ball (min_le_left _ _) hs
    have hsV : s ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at hs
        have h1 : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        have h2 : ‖s - s₀‖ < s₀.re := lt_of_lt_of_le hs (min_le_right _ _)
        have h3 := (abs_le.1 h1).1
        show 0 < s.re
        simp only [sub_re] at h3
        linarith
      · rintro ⟨i, hi⟩
        by_cases h : i = i₀
        · exact hne (by rw [← hi, h])
        · have := hiso i h s hsr
          rw [← hi, sub_self, norm_zero] at this
          linarith
    rw [hEq hsV]
    have hsum : Summable (Function.update (fun i => a i / (s - p i)) i₀ 0) := by
      refine Summable.of_norm_bounded (ha.div_const r) fun i => ?_
      by_cases h : i = i₀
      · rw [h, Function.update_self, norm_zero]; positivity
      · rw [Function.update_of_ne h, norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hiso i h s hsr)
    have hsplit := hsum.tsum_eq_add_tsum_ite' i₀
    have hG : G s = a i₀ / (s - s₀) + G₀ s := by
      rw [hGdef]
      simp only at hsplit ⊢
      rw [hsplit, hG₀def]
      congr 1
      refine tsum_congr fun i => ?_
      by_cases h : i = i₀ <;> simp [ha'def, h]
    rw [hG]
    have hne' : s - s₀ ≠ 0 := sub_ne_zero.2 hne
    field_simp
  -- 5. compare the limits at s₀
  have hlim1 : Tendsto (fun s => (s - s₀) * laplace Φ s) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s => (s - s₀) * laplace Φ s) s₀ :=
      (continuousAt_id.sub continuousAt_const).mul
        (differentiableAt_laplace hΦc hB hi₀).continuousAt
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun s => a i₀ + (s - s₀) * G₀ s) (𝓝[≠] s₀) (𝓝 (a i₀)) := by
    have hc : ContinuousAt (fun s => a i₀ + (s - s₀) * G₀ s) s₀ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hG₀an.continuousAt)
    have := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev2 : (fun s => (s - s₀) * laplace Φ s) =ᶠ[𝓝[≠] s₀] fun s => a i₀ + (s - s₀) * G₀ s :=
    eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (ball_mem_nhds s₀ hr')
      fun s hs hne => hloc s hs hne)
  exact (tendsto_nhds_unique (hlim1.congr' hev2) hlim2).symm

end LeanClassics.Weil
