/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PsiCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
The prime-counting criterion for RH (sufficient direction): if Chebyshev's function satisfies
ψ(x) = x + O(x^{1/2+ε}) for every ε > 0, then the Riemann hypothesis holds (Mathlib's
`RiemannHypothesis`, Mathlib's `Chebyshev.psi`).

Proof. With a(n) = Λ(n) − 1 and A(n) = ∑_{k ≤ n} a(k) = ψ(n) − n, partial summation gives, for
Re s > 1,  −ζ'(s)/ζ(s) − ζ(s) = ∑ a(n) n^{-s} = s · mellin f (−s),  f = 1_{(1,∞)} · A(⌊t⌋),
and the hypothesis makes the right side holomorphic on Re s > 1/2. With h(s) = (s − 1)ζ(s) entire
(`riemannZeta₁`), Φ = (s−1)h' − h + (s−1)h·g + h² equals (s−1)²(ζ' + ζ·g + ζ²), which vanishes on
Re s > 1, so Φ ≡ 0 on Re s > 1/2. At a zero ρ ≠ 1 there, (s−1)h' = h·(1 − (s−1)g − h) near ρ; the
left side has order ord_ρ h − 1 and the right side order ≥ ord_ρ h, which is finite. Contradiction.
Zeros with Re s < 1/2 reflect through Λ(s) = Λ(1 − s).
-/
import Mathlib

open Filter Asymptotics Complex ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

noncomputable section

namespace LeanClassics.Psi

/-- a(n) = Λ(n) − 1. -/
def a (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) - 1

/-- A(n) = ∑_{1 ≤ k ≤ n} a(k). -/
def A (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, a k

/-- f(t) = 1_{t > 1} · A(⌊t⌋). -/
def f (t : ℝ) : ℂ := (Set.Ioi (1 : ℝ)).indicator (fun _ => (1 : ℂ)) t * A ⌊t⌋₊

/-- The candidate continuation of −ζ'/ζ − ζ. -/
def g (s : ℂ) : ℂ := s * mellin f (-s)

lemma A_eq (n : ℕ) : A n = ((Chebyshev.psi n - n : ℝ) : ℂ) := by
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
  simp only [A, a, Finset.sum_sub_distrib, Chebyshev.psi, Nat.floor_natCast, hI]
  push_cast
  simp

lemma f_locallyIntegrableOn : MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) := by
  have hg : MeasureTheory.LocallyIntegrableOn
      ((Set.Ioi (1 : ℝ)).indicator (fun _ => (1 : ℂ))) (Set.Ici 0) :=
    (MeasureTheory.locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioi
      |>.locallyIntegrableOn _
  have := locallyIntegrableOn_mul_sum_Icc (c := a) (m := 1) le_rfl hg
  exact this.mono_set Set.Ioi_subset_Ici_self

lemma f_bot (b : ℝ) : f =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ => t ^ (-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have : t ∉ Set.Ioi (1 : ℝ) := fun h => absurd ht.2 (not_lt.mpr (le_of_lt h))
  simp [f, Set.indicator_of_notMem this]

/-- Zeros with Re s > 1/2 excluded ⇒ RH, by the functional equation. -/
lemma rh_of_no_zeros (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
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
    have h1s0 : (1 - s) ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hlt; simp at hlt; norm_num at hlt
    have h1s : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact h (1 - s) (by simp; linarith) (by intro e; exact hs0 (by linear_combination -e)) h1s
  · exact h s hgt hs1 hz

lemma LSeries_a {s : ℂ} (hs : 1 < s.re) :
    L a s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have : a = (↗ArithmeticFunction.vonMangoldt : ℕ → ℂ) - 1 := by
    funext n; simp [a]
  rw [this, LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_one_iff.mpr hs),
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries_one_eq_riemannZeta hs]

/-- ζ' in terms of h = riemannZeta₁, away from 1. -/
lemma deriv_riemannZeta_eq {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta s = ((s - 1) * deriv riemannZeta₁ s - riemannZeta₁ s) / (s - 1) ^ 2 := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hev : riemannZeta =ᶠ[nhds s] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hd := (((hasDerivAt_id s).sub_const 1).inv hs').mul
    (differentiable_riemannZeta₁ s).hasDerivAt
  simp only [id] at hd
  rw [hev.deriv_eq, show (fun z => (z - 1)⁻¹ * riemannZeta₁ z) = (fun x => x - 1)⁻¹ * riemannZeta₁
    from rfl, hd.deriv]
  simp only [Pi.inv_apply]
  field_simp
  ring

section
variable (hψ : ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
  fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε))
include hψ

lemma A_isBigO {r : ℝ} (hr : 1 / 2 < r) : (fun n : ℕ => A n) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  have hO := hψ (r - 1 / 2) (by linarith)
  rw [show (1 : ℝ) / 2 + (r - 1 / 2) = r by ring] at hO
  have h := hO.comp_tendsto tendsto_natCast_atTop_atTop
  simp only [A_eq]
  exact isBigO_ofReal_left.mpr h

lemma f_isBigO {r : ℝ} (hr : 1 / 2 < r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have h1 : (fun t : ℝ => A ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    ((A_isBigO hψ hr).comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow (by linarith) (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

lemma g_differentiableAt {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ g s := by
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + 1 / 2) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO hψ (r := (s.re + 1 / 2) / 2) (by linarith)
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma g_eq_LSeries {s : ℂ} (hs : 1 < s.re) : g s = L a s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    A_isBigO hψ (by norm_num)
  have hS : LSeriesSummable a s :=
    (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [LSeries_eq_mul_integral _ zero_le_one hs hS hO, g, mellin]
  congr 1
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
    measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, A]
    rw [mul_comm]; congr 1; ring_nf
  · intro t ht
    have : t ∉ Set.Ioi (1 : ℝ) := ht.2
    simp [f, Set.indicator_of_notMem this]

/-- Under the hypothesis, ζ has no zeros with Re s > 1/2 other than possibly at 1. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | 1 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (f := g)
      (fun z hz => (g_differentiableAt hψ hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Φ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g z + h z ^ 2 with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq_LSeries hψ hz
    rw [LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp
    have hd := deriv_riemannZeta_eq hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g z = -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΦ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 + ((z - 1) * g z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; norm_num) hΦ0
  intro hz
  have hρ : h s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  -- local identity (z − 1)·h' = h·k near s
  set k : ℂ → ℂ := fun z => 1 - (z - 1) * g z - h z with hk
  have hloc : (fun z => (z - 1)) * deriv h =ᶠ[nhds s] h * k := by
    filter_upwards [hUo.mem_nhds hs] with z hz
    have := hEq hz
    simp only [hΦ, Pi.zero_apply] at this
    simp only [Pi.mul_apply, hk]
    linear_combination this
  have hkA : AnalyticAt ℂ k s :=
    (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hgA s hs))).sub (hhA s)
  have hlinA : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hord := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hlinA (hh'A s),
    analyticOrderAt_mul (hhA s) hkA] at hord
  have hlin : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    hlinA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  rw [hlin, zero_add] at hord
  have hder := (hhA s).analyticOrderAt_deriv_add_one
  simp only [hρ, sub_zero] at hder
  have hfin : analyticOrderAt h s ≠ ⊤ := by
    refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
    simp
  have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
    intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
  have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
    calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
      _ ≤ analyticOrderAt h s + analyticOrderAt k s := le_self_add
      _ = analyticOrderAt (deriv h) s := hord.symm
  exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

/-- **ψ(x) = x + O(x^{1/2+ε}) for every ε > 0 implies the Riemann hypothesis.** -/
theorem riemannHypothesis_of_psi_bound : RiemannHypothesis :=
  rh_of_no_zeros fun _ hs hs1 => riemannZeta_ne_zero_of_half_lt_re hψ hs hs1

end

end LeanClassics.Psi
