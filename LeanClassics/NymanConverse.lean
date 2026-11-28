/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/NymanConverse.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Nyman's criterion (1950), necessary direction, and the full equivalence. Under RH the constant 1 is
a limit in L²(0, 1) of functions ∑ c_k {θ_k / x} with 0 < θ_k ≤ 1 and ∑ c_k θ_k = 0; with
`Nyman.riemannHypothesis_of_nyman` this gives RH ⇔ Nyman's criterion.

Proof (Nyman's argument with Bagchi's choice of coefficients and a smooth cut-off).
* Mellin side (`mellin_nyman`): for 0 < Re s < 1, ∫₀¹ (1 − f(x)) x^{s−1} dx = (1 + ζ(s)A(s))/s
  with A(s) = ∑ c_k θ_k^s (from `Nyman.integral_fract_div_mul_cpow`).
* Data: θ_k = 1/(k+1) and c = −b + (∑ b_n/n)·δ_1 with b_n = μ(n) n^{−ε} S(n/N), S = PNT+'s
  `Smooth1 ν (1/2)`, so ∑ c_k θ_k = 0 and A(s) = D(1+ε) − D(s+ε), D(w) = ∑ μ(n) n^{−w} S(n/N).
* Plancherel on Re s = 1/2 (`Plancherel.integral_norm_sq_mellin`) turns ∫₀¹ |1 − f|² into
  ∫ |1 + ζA|²/|s|² dξ, and 1 + ζA = [1 − ζ(s)/ζ(s+ε)] − ζ(s)[D(s+ε) − 1/ζ(s+ε)] + ζ(s)D(1+ε).
* First term: dominated convergence as ε → 0, with |ζ(s)/ζ(s+ε)| ≤ (|t|+3)^{Kε}
  (`Ratio.norm_zeta_half_le`); the zeros on the line are countable (`Zeta23.zerosIn_finite`).
* Second term: |D(s+ε) − 1/ζ(s+ε)| ≤ C N^{−ε/2}(1+|t|)^{1/8} (`Smooth.smoothed_inv_zeta`) and
  Lindelöf under RH (`RHLindelof.lindelof_of_riemannHypothesis`).
* Third term: D(1+ε) → 1/ζ(1+ε) as N → ∞ and |1/ζ(1+ε)| ≤ ε (`one_div_sub_one_le_norm_zeta`).
-/
import LeanClassics.Nyman
import LeanClassics.NymanPlancherel
import LeanClassics.NymanRatio
import LeanClassics.NymanSmooth
import LeanClassics.ZetaRealBounds

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Nyman.Converse

/-! ### 1. The Mellin transform of a Nyman function -/

/-- For `0 < Re s < 1` and `∑ c_k θ_k = 0`:
`∫₀¹ (1 − ∑ c_k {θ_k/x}) x^{s−1} dx = (1 + ζ(s) ∑ c_k θ_k^s)/s`. -/
theorem mellin_nyman {n : ℕ} (c : Fin n → ℂ) (θ : Fin n → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hsum : ∑ k, c k * (θ k : ℂ) = 0) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x in Ioc (0 : ℝ) 1, (1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1) =
      (1 + riemannZeta s * ∑ k, c k * (θ k : ℂ) ^ s) / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hh : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θ k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hfrac : ∀ k, IntegrableOn
      (fun x : ℝ => ((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := fun k => by
    refine hh.norm.mono' ((hfm k).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fract_le _)
  have hpt : ∀ x : ℝ, (1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1) =
      (x : ℂ) ^ (s - 1) - ∑ k, c k * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) :=
    fun x => by simp only [sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  simp_rw [hpt]
  rw [integral_sub hh (integrable_finsetSum _ fun k _ => (hfrac k).const_mul (c k)),
    integral_finsetSum _ fun k _ => (hfrac k).const_mul (c k)]
  simp_rw [integral_const_mul]
  have hk : ∀ k, c k * ∫ x in Ioc (0 : ℝ) 1,
      ((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
        c k * (θ k : ℂ) * (-1 / (1 - s)) - riemannZeta s / s * (c k * (θ k : ℂ) ^ s) :=
    fun k => by rw [integral_fract_div_mul_cpow (hθ k).1 (hθ k).2 hs hs1]; ring
  simp_rw [hk]
  have h1 : ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) = 1 / s := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simp; linarith)), show s - 1 + 1 = s by ring]
    simp [Complex.zero_cpow hs0]
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum]
  field_simp
  ring

/-! ### 2. The Nyman data -/

variable (ν : ℝ → ℝ)

/-- The cut-off `S = Smooth1 ν (1/2)`. -/
def S (x : ℝ) : ℝ := Smooth1 ν (1 / 2) x

/-- `b_n = μ(n) n^{−ε} S(n/N)`. -/
def bco (ε N : ℝ) (n : ℕ) : ℂ := (μ n : ℂ) * (n : ℂ) ^ (-(ε : ℂ)) * (S ν (n / N) : ℂ)

/-- The number of terms. -/
def Mn (N : ℝ) : ℕ := ⌈3 * N⌉₊

/-- `θ_k = 1/(k+1)`. -/
def θN (N : ℝ) : Fin (Mn N) → ℝ := fun k => 1 / ((k : ℝ) + 1)

/-- `c_k = −b_{k+1}`, corrected at `k = 0` (`θ = 1`) so that `∑ c_k θ_k = 0`. -/
def cN (ε N : ℝ) : Fin (Mn N) → ℂ := fun k =>
  -bco ν ε N (k + 1) +
    if (k : ℕ) = 0 then ∑ j : Fin (Mn N), bco ν ε N (j + 1) / ((j : ℂ) + 1) else 0

/-- The smoothed Möbius sum `D(w) = ∑ μ(n) n^{−w} S(n/N)`. -/
def D (N : ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-w) * (S ν (n / N) : ℂ)

lemma θN_mem (N : ℝ) (k : Fin (Mn N)) : 0 < θN N k ∧ θN N k ≤ 1 := by
  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨by unfold θN; positivity, ?_⟩
  unfold θN; rw [div_le_one (by linarith)]; exact this

lemma θN_cpow (N : ℝ) (k : Fin (Mn N)) (s : ℂ) :
    ((θN N k : ℝ) : ℂ) ^ s = ((k : ℂ) + 1) ^ (-s) := by
  have harg : ((k : ℂ) + 1).arg ≠ π := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  simp only [θN]
  push_cast
  rw [one_div, inv_cpow _ _ harg, cpow_neg]

lemma sum_cN_θN (ε N : ℝ) (hM : 0 < Mn N) : ∑ k, cN ν ε N k * (θN N k : ℂ) = 0 := by
  set T := ∑ j : Fin (Mn N), bco ν ε N (j + 1) / ((j : ℂ) + 1)
  have hθ : ∀ k : Fin (Mn N), (θN N k : ℂ) = 1 / ((k : ℂ) + 1) := fun k => by
    simp [θN]
  simp only [cN, add_mul, Finset.sum_add_distrib, hθ]
  have h0 : ∑ k : Fin (Mn N), (if (k : ℕ) = 0 then T else 0) * (1 / ((k : ℂ) + 1)) = T := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [h0]
  have : ∑ k : Fin (Mn N), -bco ν ε N (k + 1) * (1 / ((k : ℂ) + 1)) = -T := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]; ring

/-- `S(x) = 0` for `x ≥ 3`. -/
lemma S_eq_zero (suppν : ν.support ⊆ Icc (1 / 2) 2) {x : ℝ} (hx : 3 ≤ x) : S ν x = 0 := by
  obtain ⟨c, -, hc, h⟩ := Smooth1Properties_above suppν
  refine h (1 / 2) x ⟨by norm_num, by norm_num⟩ ?_
  rw [hc]
  have := Real.log_two_lt_d9
  linarith

/-- `D` is the finite sum over `n ≤ Mn N`. -/
lemma D_eq_sum (suppν : ν.support ⊆ Icc (1 / 2) 2) {N : ℝ} (hN : 0 < N) (w : ℂ) :
    D ν N w = ∑ k : Fin (Mn N), (μ (k + 1) : ℂ) * ((k : ℂ) + 1) ^ (-w) *
      (S ν (((k : ℝ) + 1) / N) : ℂ) := by
  unfold D
  rw [tsum_eq_sum (s := Finset.range (Mn N + 1)), Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun k => (μ (k + 1) : ℂ) * ((k : ℂ) + 1) ^ (-w) *
      (S ν (((k : ℝ) + 1) / N) : ℂ))]
  · simp
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h3 : 3 ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ hN]
      have : 3 * N ≤ (Mn N : ℝ) := Nat.le_ceil _
      have : (Mn N : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    simp [S_eq_zero ν suppν h3]

/-- `∑ c_k θ_k^s = D(1 + ε) − D(s + ε)`. -/
lemma sum_cN_cpow (suppν : ν.support ⊆ Icc (1 / 2) 2) {ε N : ℝ} (hN : 0 < N) (hM : 0 < Mn N)
    (s : ℂ) : ∑ k, cN ν ε N k * (θN N k : ℂ) ^ s = D ν N (1 + ε) - D ν N (s + ε) := by
  rw [D_eq_sum ν suppν hN, D_eq_sum ν suppν hN]
  have hpos : ∀ k : Fin (Mn N), ((k : ℂ) + 1) ≠ 0 := fun k => Nat.cast_add_one_ne_zero (k : ℕ)
  have hb : ∀ k : Fin (Mn N), ∀ z : ℂ, bco ν ε N (k + 1) * ((k : ℂ) + 1) ^ (-z) =
      (μ (k + 1) : ℂ) * ((k : ℂ) + 1) ^ (-(z + ε)) * (S ν (((k : ℝ) + 1) / N) : ℂ) := by
    intro k z
    simp only [bco]
    push_cast
    rw [show -(z + (ε : ℂ)) = -(ε : ℂ) + -z by ring, cpow_add _ _ (hpos k)]
    ring
  simp only [cN, add_mul, Finset.sum_add_distrib, θN_cpow]
  have h0 : ∑ k : Fin (Mn N), (if (k : ℕ) = 0 then
      ∑ j : Fin (Mn N), bco ν ε N (j + 1) / ((j : ℂ) + 1) else 0) * ((k : ℂ) + 1) ^ (-s) =
      ∑ j : Fin (Mn N), bco ν ε N (j + 1) / ((j : ℂ) + 1) := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [h0]
  have h1 : ∑ j : Fin (Mn N), bco ν ε N (j + 1) / ((j : ℂ) + 1) =
      ∑ k : Fin (Mn N), (μ (k + 1) : ℂ) * ((k : ℂ) + 1) ^ (-(1 + (ε : ℂ))) *
        (S ν (((k : ℝ) + 1) / N) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hb k 1, cpow_neg_one, div_eq_mul_inv]
  have h2 : ∑ k : Fin (Mn N), -bco ν ε N (k + 1) * ((k : ℂ) + 1) ^ (-s) =
      -∑ k : Fin (Mn N), (μ (k + 1) : ℂ) * ((k : ℂ) + 1) ^ (-(s + (ε : ℂ))) *
        (S ν (((k : ℝ) + 1) / N) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_mul, hb k s]
  rw [h1, h2]; ring

/-! ### 3. Estimates on the critical line -/

open Plancherel in
lemma sLine_eq (ξ : ℝ) : sLine ξ = (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by
  simp [sLine]

open Plancherel in
lemma sLine_add_eq (ξ ε : ℝ) :
    sLine ξ + ε = ((1 / 2 + ε : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by
  simp [sLine]; ring

/-- Under RH, `|ζ(1/2 + it)| ≤ C (1 + |t|)^{1/16}` for all real `t`. -/
lemma zeta_line_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (1 + |t|) ^ (1 / 16 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := RHLindelof.lindelof_of_riemannHypothesis hRH (1 / 16) (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => riemannZeta (1 / 2 + t * I)) (Icc (-3) 3) := by
    intro t _
    refine ContinuousAt.continuousWithinAt ?_
    have hne : (1 / 2 : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (max C₀ 0) M, le_trans (le_max_right _ _) (le_max_left _ _), fun t => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t])
    (by norm_num)
  have hC : 0 ≤ max (max C₀ 0) M := le_trans (le_max_right _ _) (le_max_left _ _)
  rcases le_or_gt |t| 3 with ht | ht
  · calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ M := hM t (abs_le.mp ht)
      _ ≤ max (max C₀ 0) M := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right hC hu
  · calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ C₀ * |t| ^ (1 / 16 : ℝ) := hC₀ t ht.le
      _ ≤ max C₀ 0 * |t| ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (max C₀ 0) M * (1 + |t|) ^ (1 / 16 : ℝ) :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by norm_num)) (by positivity) hC

open Plancherel in
lemma norm_sLine_ge (ξ : ℝ) : (1 + |2 * π * ξ|) / 4 ≤ ‖sLine ξ‖ := by
  have h1 : |(sLine ξ).re| ≤ ‖sLine ξ‖ := Complex.abs_re_le_norm _
  have h2 : |(sLine ξ).im| ≤ ‖sLine ξ‖ := Complex.abs_im_le_norm _
  have hre : (sLine ξ).re = 1 / 2 := by simp [sLine]
  have him : (sLine ξ).im = 2 * π * ξ := by simp [sLine]
  rw [hre] at h1; rw [him] at h2
  norm_num at h1
  linarith [abs_nonneg (2 * π * ξ)]

open Plancherel in
lemma sq_div_le {ξ : ℝ} {X : ℂ} {B p : ℝ}
    (hX : ‖X‖ ≤ B * (1 + |2 * π * ξ|) ^ p) :
    ‖X / sLine ξ‖ ^ 2 ≤ 16 * B ^ 2 * (1 + |2 * π * ξ|) ^ (2 * p - 2) := by
  set u : ℝ := 1 + |2 * π * ξ| with hu
  have hu0 : 0 < u := by positivity
  have hs := norm_sLine_ge ξ
  have hs0 : 0 < ‖sLine ξ‖ := by linarith
  rw [norm_div, div_pow]
  have hnum : ‖X‖ ^ 2 ≤ (B * u ^ p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hden : (u / 4) ^ 2 ≤ ‖sLine ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have hpow : (B * u ^ p) ^ 2 / (u / 4) ^ 2 = 16 * B ^ 2 * u ^ (2 * p - 2) := by
    have e1 : u ^ (2 * p - 2) = (u ^ p) ^ 2 / u ^ 2 := by
      rw [Real.rpow_sub hu0, mul_comm 2 p, Real.rpow_mul hu0.le]
      simp only [Real.rpow_two]
    rw [e1]
    field_simp
    ring
  calc ‖X‖ ^ 2 / ‖sLine ξ‖ ^ 2 ≤ (B * u ^ p) ^ 2 / (u / 4) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := hpow

lemma integrable_weight {r : ℝ} (hr : 1 < r) :
    Integrable (fun ξ : ℝ => (1 + |2 * π * ξ|) ^ (-r)) := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-r)) := integrable_one_add_norm (by simpa)
  have := h.comp_mul_left' (R := 2 * π) (by positivity)
  simpa [Real.norm_eq_abs] using this

open Plancherel in
/-- The ordinates of zeros on the critical line form a null set. -/
lemma zeros_null : volume {ξ : ℝ | riemannZeta (sLine ξ) = 0} = 0 := by
  refine Set.Countable.measure_zero ?_ _
  have hsub : {ξ : ℝ | riemannZeta (sLine ξ) = 0} ⊆
      ⋃ k : ℕ, (fun ρ : ℂ => ρ.im / (2 * π)) '' Zeta23.zerosIn (-(k : ℝ)) k := by
    intro ξ hξ
    obtain ⟨k, hk⟩ := exists_nat_gt |2 * π * ξ|
    have him : (sLine ξ).im = 2 * π * ξ := by simp [sLine]
    refine mem_iUnion.mpr ⟨k, sLine ξ, ⟨⟨hξ, by simp [sLine], by simp [sLine]; norm_num⟩, ?_, ?_⟩, ?_⟩
    · rw [him]; linarith [neg_abs_le (2 * π * ξ)]
    · rw [him]; linarith [le_abs_self (2 * π * ξ)]
    · simp only [him]; field_simp
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k => ?_)
  exact ((Zeta23.zerosIn_finite _ _).image _).countable

open Plancherel in
lemma continuous_zeta_sLine {σ : ℝ} (hσ : 1 / 2 + σ ≠ 1) :
    Continuous (fun ξ : ℝ => riemannZeta (sLine ξ + σ)) := by
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  have hne : sLine ξ + σ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [sLine] at this; exact hσ (by linarith)
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop)

open Plancherel in
/-- Under RH, with `Kε ≤ 1/4`: `|1 − ζ(s)/ζ(s+ε)| ≤ 4(1 + |t|)^{1/4}` on `s = 1/2 + it`. -/
lemma ratio_bound (hRH : RiemannHypothesis) {K : ℝ}
    (hK : ∀ t ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ‖riemannZeta ((1 / 2 : ℂ) + t * I)‖ ≤
        ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + t * I)‖ * Real.exp (K * ε * Real.log (|t| + 3)))
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hKε : K * ε ≤ 1 / 4) (ξ : ℝ) :
    ‖1 - riemannZeta (sLine ξ) / riemannZeta (sLine ξ + ε)‖ ≤
      4 * (1 + |2 * π * ξ|) ^ (1 / 4 : ℝ) := by
  set t : ℝ := 2 * π * ξ
  have hz : riemannZeta (sLine ξ + ε) ≠ 0 := by
    rw [sLine_add_eq]
    have hre : (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I).re = 1 / 2 + ε := by simp
    refine fun h => ?_
    have h1 : (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; rw [hre] at this; simp at this; linarith
    have := hRH _ h (fun ⟨n, hn⟩ => by
      have := congrArg Complex.re hn; rw [hre] at this; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) h1
    rw [hre] at this; linarith
  have hb := hK t ε hε hε4
  rw [← sLine_eq, ← sLine_add_eq] at hb
  have hu : 1 ≤ |t| + 3 := by linarith [abs_nonneg t]
  have hexp : Real.exp (K * ε * Real.log (|t| + 3)) ≤ 3 * (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)]
    calc (|t| + 3) ^ (K * ε) ≤ (|t| + 3) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu hKε
      _ ≤ (3 * (1 + |t|)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by norm_num)
      _ = 3 ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (1 + |t|) ^ (1 / 4 : ℝ) := by
          gcongr
          calc (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
  have hratio : ‖riemannZeta (sLine ξ) / riemannZeta (sLine ξ + ε)‖ ≤
      3 * (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
    calc ‖riemannZeta (sLine ξ)‖ ≤ ‖riemannZeta (sLine ξ + ε)‖ *
          Real.exp (K * ε * Real.log (|t| + 3)) := hb
      _ ≤ ‖riemannZeta (sLine ξ + ε)‖ * (3 * (1 + |t|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = _ := by ring
  have h1 : 1 ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  calc ‖1 - riemannZeta (sLine ξ) / riemannZeta (sLine ξ + ε)‖ ≤
        ‖(1 : ℂ)‖ + ‖riemannZeta (sLine ξ) / riemannZeta (sLine ξ + ε)‖ := norm_sub_le _ _
    _ ≤ 1 + 3 * (1 + |t|) ^ (1 / 4 : ℝ) := by rw [norm_one]; linarith
    _ ≤ 4 * (1 + |t|) ^ (1 / 4 : ℝ) := by linarith

/-- `|1/ζ(1 + ε)| ≤ ε`. -/
lemma norm_inv_zeta_le {ε : ℝ} (hε : 0 < ε) : ‖(riemannZeta (1 + ε))⁻¹‖ ≤ ε := by
  have h := ZetaRealBounds.one_div_sub_one_le_norm_zeta (σ := 1 + ε) (by linarith)
  rw [show (1 + ε) - 1 = ε by ring] at h
  have hpos : 0 < ‖riemannZeta ((1 + ε : ℝ) : ℂ)‖ := lt_of_lt_of_le (by positivity) h
  push_cast at h hpos
  rw [norm_inv]
  calc ‖riemannZeta (1 + ε)‖⁻¹ ≤ (1 / ε)⁻¹ := inv_anti₀ (by positivity) h
    _ = ε := by rw [one_div, inv_inv]

/-- `D(1 + ε) → 1/ζ(1 + ε)` as `N → ∞`. -/
lemma D_tendsto (suppν : ν.support ⊆ Icc (1 / 2) 2) (νpos : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℝ => D ν N (1 + ε)) atTop (𝓝 (riemannZeta (1 + ε))⁻¹) := by
  have hre : 1 < ((1 : ℂ) + ε).re := by simp; linarith
  rw [MertensRH.inv_zeta_eq_tsum hre]
  unfold D
  have hlim : ∀ n : ℕ, (μ n : ℂ) / (n : ℂ) ^ ((1 : ℂ) + ε) =
      (μ n : ℂ) * (n : ℂ) ^ (-((1 : ℂ) + ε)) * 1 := fun n => by
    rw [cpow_neg, mul_one, div_eq_mul_inv]
  simp_rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => ((n : ℝ) ^ (1 + ε))⁻¹)
    (Real.summable_nat_rpow_inv.mpr (by linarith)) (fun n => ?_) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨c, -, hc, h⟩ := Smooth1Properties_below suppν mass_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (n : ℝ))] with N hN
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hN0 : 0 < N := by linarith
    have hx : (n : ℝ) / N ≤ 1 - c * (1 / 2) := by
      rw [hc, div_le_iff₀ hN0]
      have := Real.log_two_lt_d9
      nlinarith
    rw [S, h (1 / 2) _ (by norm_num) (by positivity) hx]
    simp
  · filter_upwards [eventually_gt_atTop 0] with N hN n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : (0 : ℝ) < n / N := by positivity
    have hS0 : 0 ≤ S ν (n / N) := Smooth1Nonneg νpos hx (by norm_num : (0 : ℝ) < 1 / 2)
    have hS1 : S ν (n / N) ≤ 1 := Smooth1LeOne νpos mass_one (by norm_num : (0 : ℝ) < 1 / 2) hx
    rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos hn, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hS0]
    have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre' : (-((1 : ℂ) + ε)).re = -(1 + ε) := by simp
    rw [hre', Real.rpow_neg hn0.le]
    calc |(μ n : ℝ)| * ((n : ℝ) ^ (1 + ε))⁻¹ * S ν (n / N) ≤ 1 * ((n : ℝ) ^ (1 + ε))⁻¹ * 1 := by
          gcongr
      _ = ((n : ℝ) ^ (1 + ε))⁻¹ := by ring

/-! ### 4. The converse and the criterion -/

lemma norm_add3_sq_le (a b c : ℂ) :
    ‖a - b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h0 : 0 ≤ ‖a - b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
    norm_nonneg a, norm_nonneg b, norm_nonneg c]

open Plancherel in
/-- **Nyman (1950), necessary direction, with integer dilations** `θ_k = 1/(k+1)`: under RH, `1`
is an `L²(0, 1)` limit of functions `∑ c_k {θ_k / x}` with `∑ c_k θ_k = 0`. -/
theorem nyman_integer_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 < η := by
  intro η hη
  have ⟨ν, ContDiffν, ν_nonneg', suppν, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  obtain ⟨K, hK0, hK⟩ := Ratio.norm_zeta_half_le hRH
  obtain ⟨C₁, hC₁, hζ⟩ := zeta_line_bound hRH
  have hζξ : ∀ ξ : ℝ, ‖riemannZeta (sLine ξ)‖ ≤ C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) :=
    fun ξ => by rw [sLine_eq]; exact hζ _
  set J₂ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) with hJ₂
  set J₃ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ)) with hJ₃
  have hsne : ∀ ξ : ℝ, sLine ξ ≠ 0 := fun ξ h => by
    have := congrArg Complex.re h; simp [sLine] at this
  have hzε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ ξ : ℝ, riemannZeta (sLine ξ + ε) ≠ 0 := by
    intro ε hε hε4 ξ h
    have hre : (sLine ξ + ε).re = 1 / 2 + ε := by simp [sLine]
    have h1 : sLine ξ + ε ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; rw [hre] at this; simp at this; linarith
    have := hRH _ h (fun ⟨n, hn⟩ => by
      have := congrArg Complex.re hn; rw [hre] at this; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) h1
    rw [hre] at this; linarith
  -- the first term, by dominated convergence as ε → 0
  set F₁ : ℝ → ℝ → ℝ := fun ε ξ =>
    ‖(1 - riemannZeta (sLine ξ) / riemannZeta (sLine ξ + ε)) / sLine ξ‖ ^ 2 with hF₁
  set ε₀ : ℝ := min (1 / 4) (1 / (4 * (K + 1))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hKε : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → K * ε ≤ 1 / 4 := by
    intro ε _ hε
    have h1 : ε ≤ 1 / (4 * (K + 1)) := hε.trans (min_le_right _ _)
    calc K * ε ≤ K * (1 / (4 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hcont₁ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → Continuous (F₁ ε) := by
    intro ε hε hε4
    have hz0 : Continuous fun ξ : ℝ => riemannZeta (sLine ξ) := by
      simpa using continuous_zeta_sLine (σ := 0) (by norm_num)
    have hzε' : Continuous fun ξ : ℝ => riemannZeta (sLine ξ + ε) :=
      continuous_zeta_sLine (by linarith)
    have hs : Continuous fun ξ : ℝ => sLine ξ := by unfold sLine; fun_prop
    exact ((continuous_const.sub (hz0.div hzε' (hzε ε hε hε4))).div hs hsne).norm.pow 2
  have hbound₁ : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ξ : ℝ,
      F₁ ε ξ ≤ 16 * 4 ^ 2 * (1 + |2 * π * ξ|) ^ (-(3 / 2 : ℝ)) := by
    intro ε hε hεε ξ
    have h := sq_div_le (ξ := ξ)
      (ratio_bound hRH hK hε (hεε.trans (min_le_left _ _)) (hKε ε hε hεε) ξ)
    rw [show 2 * (1 / 4 : ℝ) - 2 = -(3 / 2) by norm_num] at h
    exact h
  set εs : ℕ → ℝ := fun j => ε₀ / ((j : ℝ) + 1) with hεs
  have hεs0 : ∀ j, 0 < εs j := fun j => by positivity
  have hεsle : ∀ j, εs j ≤ ε₀ := fun j => by
    rw [hεs]; exact div_le_self hε₀0.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hεslim : Tendsto εs atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε₀
    simp only [mul_zero] at this
    refine this.congr fun j => ?_
    rw [hεs]; ring
  have hT1 : Tendsto (fun j => ∫ ξ, F₁ (εs j) ξ) atTop (𝓝 0) := by
    have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), riemannZeta (sLine ξ) ≠ 0 := by
      rw [ae_iff]; simpa using zeros_null
    have := tendsto_integral_of_dominated_convergence
      (F := fun j ξ => F₁ (εs j) ξ) (f := fun _ => (0 : ℝ))
      (fun ξ => 16 * 4 ^ 2 * (1 + |2 * π * ξ|) ^ (-(3 / 2 : ℝ)))
      (fun j => (hcont₁ _ (hεs0 j) ((hεsle j).trans (min_le_left _ _))).aestronglyMeasurable)
      ((integrable_weight (by norm_num)).const_mul _)
      (fun j => ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbound₁ _ (hεs0 j) (hεsle j) ξ)
      (by
        filter_upwards [hae] with ξ hξ
        have hne : sLine ξ ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp [sLine] at this
        have h1 : Tendsto (fun j => riemannZeta (sLine ξ + (εs j : ℂ))) atTop
            (𝓝 (riemannZeta (sLine ξ))) := by
          have h2 : Tendsto (fun j => sLine ξ + (εs j : ℂ)) atTop (𝓝 (sLine ξ + ((0 : ℝ) : ℂ))) :=
            tendsto_const_nhds.add ((continuous_ofReal.tendsto 0).comp hεslim)
          rw [ofReal_zero, add_zero] at h2
          exact ((differentiableAt_riemannZeta hne).continuousAt.tendsto).comp h2
        have h3 := (((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := riemannZeta (sLine ξ))).div h1 hξ)).div_const
            (sLine ξ)).norm.pow 2
        rw [div_self hξ, sub_self, zero_div, norm_zero] at h3
        simpa [hF₁] using h3)
    simpa using this
  have hT3lim : Tendsto (fun j => 16 * (C₁ * (2 * εs j)) ^ 2 * J₃) atTop (𝓝 0) := by
    have := ((((hεslim.const_mul 2).const_mul C₁).pow 2).const_mul 16).mul_const J₃
    simpa using this
  obtain ⟨j, hj1, hj3⟩ := ((hT1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9))).and
    (hT3lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9)))).exists
  set ε : ℝ := εs j with hεdef
  have hε : 0 < ε := hεs0 j
  have hε4 : ε ≤ 1 / 4 := (hεsle j).trans (min_le_left _ _)
  -- the second and third terms: choose N
  obtain ⟨C₂, hC₂, hsm⟩ := Smooth.smoothed_inv_zeta hRH diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num) hε hε4
  have hT2lim : Tendsto (fun N : ℝ => 16 * (C₁ * C₂ * N ^ (-(ε / 2))) ^ 2 * J₂) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by positivity : 0 < ε / 2)).const_mul (C₁ * C₂)).pow 2
      |>.const_mul 16).mul_const J₂
    simpa using this
  have hDlim := Metric.tendsto_nhds.mp (D_tendsto ν suppν νpos mass_one hε) ε hε
  obtain ⟨N, hN1, hN2, hN3⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hT2lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9))).and hDlim)).exists
  have hN0 : 0 < N := by linarith
  have hM : 0 < Mn N := Nat.ceil_pos.mpr (by linarith)
  have hD1 : ‖D ν N (1 + ε)‖ ≤ 2 * ε := by
    rw [dist_eq_norm] at hN3
    have := norm_inv_zeta_le hε
    calc ‖D ν N (1 + ε)‖ ≤ ‖D ν N (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ +
          ‖(riemannZeta (1 + ε))⁻¹‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + ε := add_le_add hN3.le this
      _ = 2 * ε := by ring
  refine ⟨Mn N, cN ν ε N, sum_cN_θN ν ε N hM, ?_⟩
  -- Plancherel
  set g : ℝ → ℂ := fun x => 1 - ∑ k, cN ν ε N k * ((Int.fract (θN N k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θN N k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ 1 + ∑ k, ‖cN ν ε N k‖ := fun x _ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_fract_le _)
  show ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 < η
  rw [integral_norm_sq_mellin hgm hgb]
  -- the pointwise bound
  set m : ℝ → ℝ := fun ξ => 3 * (F₁ ε ξ +
    16 * (C₁ * C₂ * N ^ (-(ε / 2))) ^ 2 * (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) +
    16 * (C₁ * (2 * ε)) ^ 2 * (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ))) with hm
  have hpt : ∀ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1)‖ ^ 2 ≤ m ξ := by
    intro ξ
    have hre : (sLine ξ).re = 1 / 2 := by simp [sLine]
    rw [mellin_nyman (cN ν ε N) (θN N) (θN_mem N) (sum_cN_θN ν ε N hM)
      (by rw [hre]; norm_num) (by rw [hre]; norm_num), sum_cN_cpow ν suppν hN0 hM]
    set s := sLine ξ
    set z := riemannZeta s
    set X₁ : ℂ := 1 - z / riemannZeta (s + ε)
    set X₂ : ℂ := z * (D ν N (s + ε) - (riemannZeta (s + ε))⁻¹)
    set X₃ : ℂ := z * D ν N (1 + ε)
    have halg : (1 + z * (D ν N (1 + ε) - D ν N (s + ε))) / s = X₁ / s - X₂ / s + X₃ / s := by
      simp only [X₁, X₂, X₃, div_eq_mul_inv]; ring
    have h2 : ‖D ν N (s + ε) - (riemannZeta (s + ε))⁻¹‖ ≤
        C₂ * N ^ (-(ε / 2)) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ) := by
      rw [sLine_add_eq]; exact hsm N hN1 (2 * π * ξ)
    have hu : 0 < 1 + |2 * π * ξ| := by positivity
    have hX₂ : ‖X₂‖ ≤ C₁ * C₂ * N ^ (-(ε / 2)) * (1 + |2 * π * ξ|) ^ (3 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N (s + ε) - (riemannZeta (s + ε))⁻¹‖ ≤
            (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) *
              (C₂ * N ^ (-(ε / 2)) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (hζξ ξ) h2 (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * N ^ (-(ε / 2)) *
              ((1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hu]; norm_num
    have hX₃ : ‖X₃‖ ≤ C₁ * (2 * ε) * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N (1 + ε)‖ ≤ (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) * (2 * ε) :=
            mul_le_mul (hζξ ξ) hD1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ := sq_div_le (ξ := ξ) hX₂
    have b₃ := sq_div_le (ξ := ξ) hX₃
    rw [show 2 * (3 / 16 : ℝ) - 2 = -(13 / 8) by norm_num] at b₂
    rw [show 2 * (1 / 16 : ℝ) - 2 = -(15 / 8) by norm_num] at b₃
    rw [halg]
    refine (norm_add3_sq_le _ _ _).trans ?_
    simp only [hm, hF₁]
    gcongr
  -- integrate
  have hF₁int : Integrable (F₁ ε) :=
    ((integrable_weight (r := 3 / 2) (by norm_num)).const_mul (16 * 4 ^ 2)).mono'
      (hcont₁ ε hε hε4).aestronglyMeasurable (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hbound₁ ε hε (hεsle j) ξ)
  have hw₂ := (integrable_weight (r := 13 / 8) (by norm_num)).const_mul
    (16 * (C₁ * C₂ * N ^ (-(ε / 2))) ^ 2)
  have hw₃ := (integrable_weight (r := 15 / 8) (by norm_num)).const_mul (16 * (C₁ * (2 * ε)) ^ 2)
  have hmint : Integrable m := ((hF₁int.add hw₂).add hw₃).const_mul 3
  have hint_m : ∫ ξ, m ξ = 3 * ((∫ ξ, F₁ ε ξ) + 16 * (C₁ * C₂ * N ^ (-(ε / 2))) ^ 2 * J₂ +
      16 * (C₁ * (2 * ε)) ^ 2 * J₃) := by
    have e1 := integral_add (hF₁int.add hw₂) hw₃
    have e2 := integral_add hF₁int hw₂
    simp only [Pi.add_apply] at e1 e2
    simp only [hm]
    rw [integral_const_mul, e1, e2, integral_const_mul, integral_const_mul]
  calc (∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1)‖ ^ 2) ≤ ∫ ξ, m ξ :=
        integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) hmint (ae_of_all _ hpt)
    _ < η := by rw [hint_m]; linarith

/-- **Nyman (1950), necessary direction.** Under RH, `1` is an `L²(0, 1)` limit of functions
`∑ c_k {θ_k / x}` with `0 < θ_k ≤ 1` and `∑ c_k θ_k = 0`. -/
theorem nyman_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
      (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 < η := by
  intro η hη
  obtain ⟨n, c, hsum, hint⟩ := nyman_integer_of_riemannHypothesis hRH η hη
  refine ⟨n, c, fun k => 1 / ((k : ℝ) + 1), fun k => ⟨by positivity, ?_⟩, hsum, hint⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]

/-- **Nyman's criterion (1950)**: RH holds iff `1` is an `L²(0, 1)` limit of functions
`∑ c_k {θ_k / x}` with `0 < θ_k ≤ 1` and `∑ c_k θ_k = 0`. -/
theorem riemannHypothesis_iff_nyman :
    RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
      (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 < η :=
  ⟨nyman_of_riemannHypothesis, riemannHypothesis_of_nyman⟩

end LeanClassics.Nyman.Converse
