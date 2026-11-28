/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MertensCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Littlewood's criterion (1912), the sufficient direction: if the Mertens function satisfies
M(x) = ∑_{n ≤ x} μ(n) = O(x^{1/2+ε}) for every ε > 0, then the Riemann hypothesis holds
(Mathlib's `RiemannHypothesis`).

Proof. By partial summation (Mathlib's `LSeries_eq_mul_integral`), for Re s > 1
  1/ζ(s) = ∑ μ(n) n^{-s} = s ∫_1^∞ M(t) t^{-s-1} dt = s · mellin f (−s),
where f = 1_{(1,∞)} · M(⌊t⌋). Under the hypothesis the Mellin transform is holomorphic on
Re s > 1/2 (`mellin_differentiableAt_of_isBigO_rpow`). So Φ(s) = ζ₁(s)·s·mellin f(−s) − (s − 1),
with ζ₁(s) = (s − 1)ζ(s) entire (`riemannZeta₁`), is holomorphic on the half-plane and vanishes on
Re s > 1, hence everywhere on Re s > 1/2 by the identity theorem. A zero s ≠ 1 of ζ there would give
Φ(s) = −(s − 1) ≠ 0. Zeros with Re s < 1/2 reflect to Re s > 1/2 through Λ(s) = Λ(1 − s).
-/
import Mathlib

open Filter Asymptotics Complex ArithmeticFunction
open scoped ArithmeticFunction.Moebius LSeries.notation

noncomputable section

namespace LeanClassics.Mertens

/-- Partial sums of μ, as complex numbers. -/
def M (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)

/-- f(t) = 1_{t > 1} · M(⌊t⌋). -/
def f (t : ℝ) : ℂ := (Set.Ioi (1 : ℝ)).indicator (fun _ => (1 : ℂ)) t * M ⌊t⌋₊

/-- The candidate continuation of 1/ζ. -/
def g (s : ℂ) : ℂ := s * mellin f (-s)

lemma f_locallyIntegrableOn : MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) := by
  have hg : MeasureTheory.LocallyIntegrableOn
      ((Set.Ioi (1 : ℝ)).indicator (fun _ => (1 : ℂ))) (Set.Ici 0) :=
    (MeasureTheory.locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioi
      |>.locallyIntegrableOn _
  have := locallyIntegrableOn_mul_sum_Icc (c := fun k => (μ k : ℂ)) (m := 1) le_rfl hg
  exact this.mono_set Set.Ioi_subset_Ici_self

lemma f_bot (b : ℝ) : f =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ => t ^ (-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have : t ∉ Set.Ioi (1 : ℝ) := fun h => absurd ht.2 (not_lt.mpr (le_of_lt h))
  simp [f, Set.indicator_of_notMem this]

section
variable (hM : ∀ ε > 0, (fun n : ℕ => M n) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε))
include hM

lemma f_isBigO {r : ℝ} (hr : 1 / 2 < r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have hO := hM (r - 1 / 2) (by linarith)
  rw [show (1 : ℝ) / 2 + (r - 1 / 2) = r by ring] at hO
  have h1 : (fun t : ℝ => M ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow (by linarith) (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

lemma g_differentiableAt {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ g s := by
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + 1 / 2) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO hM (r := (s.re + 1 / 2) / 2) (by linarith)
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma g_eq_LSeries {s : ℂ} (hs : 1 < s.re) : g s = L ↗μ s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have := hM (1 / 2) (by norm_num)
    rw [show (1:ℝ) / 2 + 1 / 2 = 1 by norm_num] at this
    simpa [M] using this
  rw [LSeries_eq_mul_integral _ zero_le_one hs
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs) hO, g, mellin]
  congr 1
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
    measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, M]
    rw [mul_comm]; congr 1; ring_nf
  · intro t ht
    have : t ∉ Set.Ioi (1 : ℝ) := ht.2
    simp [f, Set.indicator_of_notMem this]

/-- Under the hypothesis, ζ has no zeros with Re s > 1/2. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_one_ne_zero
  set U : Set ℂ := {z | 1 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  set Φ : ℂ → ℂ := fun z => riemannZeta₁ z * g z - (z - 1) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun z hz =>
    ((differentiable_riemannZeta₁ z).mul (g_differentiableAt hM hz)
      |>.sub (differentiableAt_id.sub_const 1)).differentiableWithinAt
  have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have h1 := LSeries_zeta_mul_Lseries_moebius hz
    rw [LSeries_zeta_eq_riemannZeta hz] at h1
    simp only [hΦ, Pi.zero_apply, g_eq_LSeries hM hz]
    rw [riemannZeta_eq_inv_sub_mul hz1] at h1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp at h1
    linear_combination h1
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; norm_num) hΦ0
  intro hz
  have h := hEq hs
  have hz₁ : riemannZeta₁ s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  simp only [hΦ, hz₁, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h
  exact hs1 (sub_eq_zero.mp h)

/-- **Littlewood's criterion** (sufficient direction): if M(x) = O(x^{1/2+ε}) for every ε > 0,
the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_mertens_bound : RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · -- reflect: 1 − s is a zero with Re > 1/2
    have hs0 : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at hz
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
    exact riemannZeta_ne_zero_of_half_lt_re hM (by simp; linarith) h1s
  · exact riemannZeta_ne_zero_of_half_lt_re hM hgt hz

end

/-- **Littlewood's criterion**, stated with Mathlib's Möbius function only: if
∑_{k ≤ n} μ(k) = O(n^{1/2+ε}) for every ε > 0, then `RiemannHypothesis`. -/
theorem littlewood_criterion
    (h : ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    RiemannHypothesis :=
  riemannHypothesis_of_mertens_bound h

end LeanClassics.Mertens
