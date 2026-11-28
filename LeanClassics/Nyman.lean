/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Nyman.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Nyman's criterion (1950), sufficient direction. Let ρ(x) = {x} (fractional part). If the constant 1
is a limit in L²(0, 1) of functions f(x) = ∑ c_k {θ_k / x} with 0 < θ_k ≤ 1 and ∑ c_k θ_k = 0, then
RH holds.

Proof. For 0 < Re s < 1 and 0 < θ ≤ 1,
  ∫₀¹ {θ/x} x^{s−1} dx = −θ/(1 − s) − θ^s ζ(s)/s,
from the substitutions x = θ/u (Mathlib's `mellin_comp_inv`, `mellin_comp_mul_left`) and
ζ(s) = s/(s − 1) − s ∫₁^∞ {u} u^{−s−1} du (PNT+'s `Zeta0EqZeta` with N = 1). At a zero ρ of ζ with
1/2 < Re ρ < 1 this gives ∫₀¹ (1 − f(x)) x^{ρ−1} dx = 1/ρ + (∑ c_k θ_k)/(1 − ρ) = 1/ρ, while
|∫₀¹ g x^{ρ−1}| ≤ (t ∫|g|² + (1/t) ∫ x^{2Re ρ − 2})/2 for every t > 0, which is small when ∫|1 − f|²
is small. Zeros with Re < 1/2 are reflected by the functional equation; Re ≥ 1 is Mathlib's
`riemannZeta_ne_zero_of_one_le_re`. The converse (RH ⇒ the approximation) and the full equivalence
`Converse.riemannHypothesis_iff_nyman` are in `NymanConverse.lean`.
-/
import Zeta23.FromPNTPlus.ZetaBounds
import Mathlib.Analysis.MellinTransform

open Complex MeasureTheory Set Filter

noncomputable section

namespace LeanClassics.Nyman

/-- `K(s) = ∫₁^∞ {u} u^{−s−1} du`. -/
def K (s : ℂ) : ℂ := ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)

lemma measurable_fract_cpow (s : ℂ) :
    Measurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) :=
  (Complex.measurable_ofReal.comp measurable_fract).mul
    (Complex.measurable_ofReal.pow_const _)

lemma norm_fract_le (u : ℝ) : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
  exact (Int.fract_lt_one u).le

lemma integrableOn_fract_cpow {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi a) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  refine hint.mono' (measurable_fract_cpow s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := ha.trans hu
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
  calc ‖((Int.fract u : ℝ) : ℂ)‖ * u ^ (-s - 1).re ≤ 1 * u ^ (-s - 1).re :=
        mul_le_mul_of_nonneg_right (norm_fract_le u) (by positivity)
    _ = u ^ (-s.re - 1) := by simp

/-- `ζ(s) = s/(s − 1) − s ∫₁^∞ {u} u^{−s−1} du` for `Re s > 0`, `s ≠ 1`. -/
lemma zeta_eq_K {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * K s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs10 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  rw [← Zeta0EqZeta (N := 1) one_pos hs hs1]
  have hI1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have hval : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    rw [show -s - 1 + 1 = -s by ring]
    simp
  have hJ : ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) =
      1 / 2 * (1 / s) - K s := by
    rw [← hval, ← integral_const_mul, K,
      ← integral_sub (hI1.const_mul _) (integrableOn_fract_cpow hs one_pos)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
    have hxc : (x : ℂ) ^ (s + 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; simp [hx0.ne']
    have hneg : (x : ℂ) ^ (-s - 1) = ((x : ℂ) ^ (s + 1))⁻¹ := by
      rw [show -s - 1 = -(s + 1) by ring, Complex.cpow_neg]
    rw [hneg, Int.fract]
    push_cast
    field_simp
    ring
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_zero, zero_add]
  rw [hJ]
  field_simp
  ring

/-- `H_θ(u) = 1_{u ≥ θ} {u}`. -/
def H (θ : ℝ) : ℝ → ℂ := (Ici θ).indicator fun u => ((Int.fract u : ℝ) : ℂ)

/-- **The Mellin transform of `{θ/x}` on `(0, 1)`.** For `0 < θ ≤ 1` and `0 < Re s < 1`,
`∫₀¹ {θ/x} x^{s−1} dx = −θ/(1 − s) − θ^s ζ(s)/s`. -/
theorem integral_fract_div_mul_cpow {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s.re < 1) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      -(θ : ℂ) / (1 - s) - (θ : ℂ) ^ s * riemannZeta s / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hsne1 : s ≠ 1 := fun h => by simp [h] at hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsne1)
  have hs10 : s - 1 ≠ 0 := sub_ne_zero.2 hsne1
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  -- the integral is the Mellin transform of t ↦ H θ (θ t⁻¹)
  have step1 : ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      mellin (fun t => H θ (θ * t⁻¹)) s := by
    rw [mellin, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [H, Set.indicator, mem_Iic, mem_Ici, smul_eq_mul]
    by_cases h1 : t ≤ 1
    · have : θ ≤ θ * t⁻¹ := le_mul_of_one_le_right hθ.le ((one_le_inv₀ ht0).2 h1)
      rw [if_pos h1, if_pos this, div_eq_mul_inv, mul_comm]
    · have : ¬ θ ≤ θ * t⁻¹ := by
        intro h
        exact h1 ((one_le_inv₀ ht0).1 ((le_mul_iff_one_le_right hθ).1 h))
      rw [if_neg h1, if_neg this, mul_zero]
  -- invert (x = 1/t) and rescale (u = θ t)
  have step2 : mellin (fun t => H θ (θ * t⁻¹)) s = (θ : ℂ) ^ s * mellin (H θ) (-s) := by
    rw [show mellin (fun t => H θ (θ * t⁻¹)) s = mellin (fun u => H θ (θ * u)) (-s) from
      mellin_comp_inv (fun u => H θ (θ * u)) s, mellin_comp_mul_left (H θ) (-s) hθ, neg_neg,
      smul_eq_mul]
  have step4 : mellin (H θ) (-s) =
      ∫ u in Ioi θ, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [mellin]
    conv_rhs => rw [← integral_Ici_eq_integral_Ioi]
    have hset : Ici θ = Ioi 0 ∩ Ici θ := by
      ext u
      simp only [mem_Ici, mem_inter_iff, mem_Ioi]
      constructor
      · intro h; exact ⟨by linarith, h⟩
      · exact fun h => h.2
    rw [hset, ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [H, Set.indicator, mem_Ici, smul_eq_mul]
    split_ifs <;> ring
  have hInt := integrableOn_fract_cpow hs hθ
  have step5 : ∫ u in Ioi θ, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      (∫ u in Ioc θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) + K s := by
    have h1 : IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) :=
      hInt.mono_set (Ioi_subset_Ioi hθ1)
    rw [← Ioc_union_Ioi_eq_Ioi hθ1, setIntegral_union
      (Set.disjoint_left.2 fun u hu hu' => (not_lt.2 hu.2) hu' : Disjoint (Ioc θ 1) (Ioi (1 : ℝ)))
      (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))
      (hInt.mono_set Ioc_subset_Ioi_self) h1]
    rfl
  have step6 : ∫ u in Ioc θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      (1 - (θ : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [integral_Ioc_eq_integral_Ioo]
    have : ∫ u in Ioo θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
        ∫ u in Ioo θ 1, (u : ℂ) ^ (-s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu0 : (0 : ℝ) < u := hθ.trans hu.1
      have hu0c : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      rw [Int.fract_eq_self.2 ⟨hu0.le, hu.2⟩, Complex.cpow_sub _ _ hu0c, Complex.cpow_one]
      field_simp
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ1,
      integral_cpow (Or.inl (by simp; linarith)), show -s + 1 = 1 - s by ring]
    push_cast
    rw [Complex.one_cpow]
  have hKs : K s = (s / (s - 1) - riemannZeta s) / s := by
    rw [zeta_eq_K hs hsne1]; field_simp; ring
  have hθs : (θ : ℂ) ^ s * (θ : ℂ) ^ (1 - s) = θ := by
    rw [← Complex.cpow_add _ _ hθc, show s + (1 - s) = 1 by ring, Complex.cpow_one]
  have hz : 1 / (1 - s) + 1 / (s - 1) = 0 := by field_simp; ring
  rw [step1, step2, step4, step5, step6, hKs]
  rw [show (θ : ℂ) ^ s * ((1 - (θ : ℂ) ^ (1 - s)) / (1 - s) + (s / (s - 1) - riemannZeta s) / s) =
      (θ : ℂ) ^ s * (1 / (1 - s) + 1 / (s - 1)) - ((θ : ℂ) ^ s * (θ : ℂ) ^ (1 - s)) / (1 - s) -
        (θ : ℂ) ^ s * riemannZeta s / s by field_simp; ring, hθs, hz]
  ring

/-! ### The criterion -/

/-- If ζ has no zeros with `1/2 < Re s < 1`, then RH (reflection by the functional equation). -/
lemma riemannHypothesis_of_strip
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  have hgt : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := fun s hs => by
    rcases lt_or_ge s.re 1 with h1 | h1
    · exact h s hs h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
  intro s hz htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt'
  · have hs0 : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at hz
    have hΓ : Gammaℝ s ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, rfl⟩
      rcases n with _ | n
      · simp at hs0
      · exact htriv ⟨n, by push_cast; ring⟩
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
      exact hz.resolve_right hΓ
    have h1s : riemannZeta (1 - s) = 0 := by
      have : (1 - s) ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; rw [← h] at hlt; simp at hlt; norm_num at hlt
      rw [riemannZeta_def_of_ne_zero this, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact hgt (1 - s) (by simp; linarith) h1s
  · exact hgt s hgt' hz

/-- **Nyman (1950), sufficient direction.** If `1` is an `L²(0, 1)` limit of functions
`∑ c_k {θ_k / x}` with `0 < θ_k ≤ 1` and `∑ c_k θ_k = 0`, then RH holds. -/
theorem riemannHypothesis_of_nyman
    (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
      (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 < ε) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_strip fun ρ hρ hρ1 hz => ?_
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hρ; linarith
  have hρpos : 0 < ρ.re := by linarith
  have hnρ : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  -- h(x) = x^{ρ−1} and B = ∫₀¹ |h|²
  have hh : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (ρ - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  have hBint : IntegrableOn (fun x : ℝ => x ^ (2 * ρ.re - 2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  set B : ℝ := ∫ x in Ioc (0 : ℝ) 1, x ^ (2 * ρ.re - 2) with hB
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioc fun x hx => by
    have : (0 : ℝ) < x := hx.1
    positivity
  set a : ℝ := 1 / ‖ρ‖ with ha
  have ha0 : 0 < a := by positivity
  set t : ℝ := 2 * (B + 1) / a with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨n, c, θ, hθ, hsum, hA⟩ := h (a / (2 * t)) (by positivity)
  set g : ℝ → ℂ := fun x => 1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θ k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x, ‖g x‖ ≤ 1 + ∑ k, ‖c k‖ := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_fract_le _)
  have hg2 : IntegrableOn (fun x => ‖g x‖ ^ 2) (Ioc (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (hgm.norm.pow_const 2).aestronglyMeasurable (M := (1 + ∑ k, ‖c k‖) ^ 2) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgb x) 2
  -- the identity ∫₀¹ g(x) x^{ρ−1} dx = 1/ρ
  have hfrac : ∀ k, IntegrableOn
      (fun x : ℝ => ((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) (Ioc 0 1) := fun k => by
    refine hh.norm.mono' ((hfm k).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fract_le _)
  have hid : ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (ρ - 1) = 1 / ρ := by
    have hpt : ∀ x, g x * (x : ℂ) ^ (ρ - 1) = (x : ℂ) ^ (ρ - 1) -
        ∑ k, c k * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) := fun x => by
      simp only [hg, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
    simp_rw [hpt]
    rw [integral_sub hh (integrable_finsetSum _ fun k _ => (hfrac k).const_mul (c k)),
      integral_finsetSum _ fun k _ => (hfrac k).const_mul (c k)]
    simp_rw [integral_const_mul]
    have hk : ∀ k, c k * ∫ x in Ioc (0 : ℝ) 1,
        ((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) = -(c k * θ k) / (1 - ρ) := fun k => by
      rw [integral_fract_div_mul_cpow (hθ k).1 (hθ k).2 hρpos hρ1, hz]; ring
    simp_rw [hk]
    have h1 : ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) = 1 / ρ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_cpow (Or.inl (by simp; linarith)), show ρ - 1 + 1 = ρ by ring]
      simp [Complex.zero_cpow hρ0]
    rw [h1, ← Finset.sum_div, Finset.sum_neg_distrib, hsum]
    simp
  -- the Cauchy–Schwarz-type bound
  have hamgm : ∀ u v : ℝ, u * v ≤ (t * u ^ 2 + v ^ 2 / t) / 2 := fun u v => by
    have key : (t * u ^ 2 + v ^ 2 / t) / 2 - u * v = (t * u - v) ^ 2 / (2 * t) := by
      field_simp; ring
    have : 0 ≤ (t * u - v) ^ 2 / (2 * t) := by positivity
    linarith
  have hnorm_h : ∀ x ∈ Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2 = x ^ (2 * ρ.re - 2) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    congr 1; simp; ring
  have hbound : ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (ρ - 1)‖ ≤
      (t * ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2) / 2 + B / t / 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hR : IntegrableOn (fun x : ℝ => (t * ‖g x‖ ^ 2 + x ^ (2 * ρ.re - 2) / t) / 2) (Ioc 0 1) :=
      ((hg2.const_mul t).add (hBint.div_const t)).div_const 2
    calc ∫ x in Ioc (0 : ℝ) 1, ‖g x * (x : ℂ) ^ (ρ - 1)‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, (t * ‖g x‖ ^ 2 + x ^ (2 * ρ.re - 2) / t) / 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hR
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
          simp only
          rw [norm_mul, ← hnorm_h x hx]; exact hamgm _ _
      _ = (t * ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2) / 2 + B / t / 2 := by
          rw [integral_div, integral_add (hg2.const_mul t) (hBint.div_const t), integral_const_mul,
            integral_div]
          ring
  rw [hid, norm_div, norm_one] at hbound
  have hA0 : 0 ≤ ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  have h1 : t * (∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2) < a / 2 := by
    have := mul_lt_mul_of_pos_left hA ht0
    calc _ < t * (a / (2 * t)) := this
      _ = a / 2 := by field_simp
  have h2 : B / t ≤ a / 2 := by
    rw [ht, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have : 1 / ‖ρ‖ < 1 / ‖ρ‖ := by
    calc 1 / ‖ρ‖ ≤ _ := hbound
      _ < a / 2 / 2 + a / 2 / 2 + a / 2 := by linarith
      _ = 1 / ‖ρ‖ := by rw [ha]; ring
  exact lt_irrefl _ this

end LeanClassics.Nyman
