/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RiemannVonMangoldt.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
The Riemann–von Mangoldt formula (von Mangoldt 1905):

  N(T) = (T / 2π) log (T / 2π) − T / 2π + O(log T),

where N(T) counts, with multiplicity, the zeros ρ of the Riemann zeta function in the critical strip
0 < Re ρ < 1 with 0 < Im ρ ≤ T.

The zeta23 library (anthropics/zeta-23-lean) proves the dyadic form
N(T, 2T) = (T/2π)(log(T/2π) + 2 log 2 − 1) + O(log T) (`Zeta23.RvM.rvM_main`). Summing dyadic windows
loses a factor log T in the error, so this file re-runs zeta23's argument once on the single
window (c, T] for a fixed zero-free height c, using its pieces unchanged:
  * the folded argument principle `N_eq_halfContour_completedZeta` and the split Λ = Γℝ·ζ,
  * the Γ-side identity `gamma_side`, turning the Γℝ part into ∫ μ,
  * Backlund's horizontal bound `backlund_horizontal` and `vertical_two` for the ζ part,
  * the local count `zeta_local_zero_count`.
The one new ingredient is the cumulative main term: with F(T) = (T/2π)(log(T/2π) − 1), the identity
F(2T) − F(T) = T·ell1(T)/(2π) holds exactly, so zeta23's dyadic Stirling estimate
|∫_T^{2T} μ − T·ell1(T)/(2π)| ≤ C/T telescopes with a summable error, and ∫_c^T μ = F(T) + O(1).

The statement uses only Mathlib's `riemannZeta`, `analyticOrderAt` and `finsum`.
-/
import Zeta23.RvM.Statement
import Zeta23.RvM.Backlund
import Zeta23.GammaFacts.Complete

open Filter Complex
open Zeta23 Zeta23.RvM

noncomputable section

namespace LeanClassics.RvM

/-- The main term F(T) = (T/2π)(log(T/2π) − 1). -/
def F (T : ℝ) : ℝ := T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1)

lemma F_two_mul_sub {T : ℝ} (hT : 0 < T) : F (2 * T) - F T = T * ell1 T / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  unfold F ell1 l
  rw [hlog]
  field_simp
  ring

lemma continuousOn_F {a b : ℝ} (ha : 0 < a) : ContinuousOn F (Set.Icc a b) := by
  unfold F
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.log (by fun_prop)
  intro x hx
  have : 0 < x := lt_of_lt_of_le ha hx.1
  positivity

/-- **Cumulative Stirling.** For a fixed base point `c`, ∫_c^T μ − F(T) is bounded for large T. -/
lemma integral_mu_sub_F_bounded (c : ℝ) :
    ∃ M T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → |(∫ t in c..T, mu t) - F T| ≤ M := by
  obtain ⟨Cμ, Tμ, hCμ⟩ := gammaFacts.int_mu
  have hμc : Continuous mu := mu_continuous gammaFacts
  set T₀ : ℝ := max Tμ 1 with hT₀def
  have hT₀ : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set E : ℝ → ℝ := fun T => (∫ t in c..T, mu t) - F T with hE
  -- E is bounded on [T₀, 2T₀]
  have hEc : ContinuousOn E (Set.Icc T₀ (2 * T₀)) := by
    have h1 : Continuous fun T => ∫ t in c..T, mu t :=
      intervalIntegral.continuous_primitive (fun a b => hμc.intervalIntegrable a b) c
    exact h1.continuousOn.sub (continuousOn_F hT₀)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc).exists_bound_of_continuousOn hEc
  -- one dyadic step
  have hstep : ∀ T : ℝ, T₀ ≤ T → |E (2 * T) - E T| ≤ |Cμ| / T := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
    have hsplit : (∫ t in c..(2 * T), mu t) - ∫ t in c..T, mu t = ∫ t in T..(2 * T), mu t :=
      intervalIntegral.integral_interval_sub_left (hμc.intervalIntegrable _ _)
        (hμc.intervalIntegrable _ _)
    have hdiff : E (2 * T) - E T = (∫ t in T..(2 * T), mu t) - T * ell1 T / (2 * Real.pi) := by
      simp only [hE]
      rw [← F_two_mul_sub hTpos, ← hsplit]
      ring
    rw [hdiff]
    refine (hCμ T (le_trans (le_max_left _ _) hT)).trans ?_
    exact div_le_div_of_nonneg_right (le_abs_self _) hTpos.le
  -- induction over dyadic ranges
  set B : ℝ := M₀ + 2 * |Cμ| / T₀ with hB
  have hind : ∀ n : ℕ, ∀ T : ℝ, T₀ ≤ T → T ≤ 2 ^ (n + 1) * T₀ →
      |E T| ≤ B - 2 * |Cμ| / T := by
    intro n
    induction n with
    | zero =>
      intro T hT1 hT2
      have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT1
      have h0 : ‖E T‖ ≤ M₀ := hM₀ T ⟨hT1, by simpa using hT2⟩
      rw [Real.norm_eq_abs] at h0
      have : 2 * |Cμ| / T ≤ 2 * |Cμ| / T₀ :=
        div_le_div_of_nonneg_left (by positivity) hT₀ hT1
      linarith
    | succ n ih =>
      intro T hT1 hT2
      have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT1
      rcases le_or_gt T (2 * T₀) with hsmall | hbig
      · exact ih T hT1 (le_trans hsmall (by
          have : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; nlinarith))
      · have hh1 : T₀ ≤ T / 2 := by linarith
        have hh2 : T / 2 ≤ 2 ^ (n + 1) * T₀ := by
          rw [pow_succ] at hT2
          linarith
        have hprev := ih (T / 2) hh1 hh2
        have hs := hstep (T / 2) hh1
        rw [show 2 * (T / 2) = T by ring] at hs
        have hdiv : |Cμ| / (T / 2) = 2 * |Cμ| / T := by field_simp
        have hdiv2 : 2 * |Cμ| / (T / 2) = 4 * |Cμ| / T := by field_simp; ring
        rw [hdiv] at hs
        rw [hdiv2] at hprev
        have htri : |E T| ≤ |E (T / 2)| + |E T - E (T / 2)| := by
          have := abs_add_le (E (T / 2)) (E T - E (T / 2))
          simpa using this
        have h4 : 4 * |Cμ| / T = 2 * |Cμ| / T + 2 * |Cμ| / T := by ring
        linarith
  refine ⟨B, T₀, hT₀, fun T hT => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / T₀) (by norm_num : (1:ℝ) < 2)
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  have hle : T ≤ 2 ^ (n + 1) * T₀ := by
    have : T < 2 ^ n * T₀ := by rwa [div_lt_iff₀ hT₀] at hn
    have h2 : (2:ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    nlinarith
  have := hind n T hT hle
  have : 0 ≤ 2 * |Cμ| / T := by positivity
  show |E T| ≤ B
  linarith

/-- log x ≤ 2 log T when 0 < x ≤ T². -/
lemma log_le_two_log {x T : ℝ} (hx : 0 < x) (hxT : x ≤ T ^ 2) : Real.log x ≤ 2 * Real.log T := by
  calc Real.log x ≤ Real.log (T ^ 2) := Real.log_le_log hx hxT
    _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring

/-- **Riemann–von Mangoldt, against zeta23's counting function.** -/
theorem Ncount_zero_sub_F : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Ncount 0 T : ℝ) - F T| ≤ C * Real.log T := by
  obtain ⟨CB, TB, hB⟩ := backlund_horizontal
  obtain ⟨A₀, hA₀1, hA₀⟩ := zeta_local_zero_count
  obtain ⟨CM, hCM0, hCM⟩ := mu_le_log gammaFacts
  have hμc : Continuous mu := mu_continuous gammaFacts
  -- the fixed lower height c: zero-free, ≥ max TB 4
  obtain ⟨c, hcmem, hgc⟩ := exists_goodHeight (max TB 4)
  have hc4 : 4 ≤ c := le_trans (le_max_right _ _) hcmem.1
  have hcTB : TB ≤ c := le_trans (le_max_left _ _) hcmem.1
  obtain ⟨M, Tm, hTm, hM⟩ := integral_mu_sub_F_bounded c
  -- constant part of the error
  set K : ℝ := (Ncount 0 c : ℝ) + |CB| * Real.log c + 1 + |M| with hK
  refine ⟨K + 3 * |CB| + 2 * CM + 2 * A₀, max (max (c + 1) Tm) 3, fun T hT => ?_⟩
  have hTc : c + 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTm' : Tm ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : 5 ≤ T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- the upper zero-free height T₂ ∈ [T, T+1]
  obtain ⟨T₂, hT₂mem, hg2⟩ := exists_goodHeight T
  have hT₂a : T ≤ T₂ := hT₂mem.1
  have hT₂b : T₂ ≤ T + 1 := hT₂mem.2
  have h1c : 1 ≤ c := by linarith
  have hcT₂ : c < T₂ := by linarith
  -- argument principle on (c, T₂]
  have hN := N_eq_halfContour_completedZeta h1c hcT₂ hgc hg2
  have hsplit := halfContour_completedZeta_split h1c hcT₂ hgc hg2
  have hgam := gamma_side (T₁ := c) (T₂ := T₂) (by linarith) (by linarith)
  have h5 : (Ncount c T₂ : ℝ)
      = (1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im + ∫ t in c..T₂, mu t := by
    rw [hN, hsplit, Complex.add_im, mul_add, hgam]
  -- the ζ half-contour is O(log T)
  have hζbound : |(halfContour (logDeriv riemannZeta) c T₂).im|
      ≤ |CB| * Real.log c + Real.pi + |CB| * Real.log T₂ := by
    have hbk1 := hB c hcTB hgc
    have hbk2 := hB T₂ (by linarith) hg2
    have hvert := vertical_two c T₂
    have hlogc0 : 0 ≤ Real.log c := Real.log_nonneg h1c
    have hlog₂0 : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
    unfold halfContour
    have hmulI : ((∫ t in c..T₂, logDeriv riemannZeta (2 + t * I)) * I).im
        = (∫ t in c..T₂, logDeriv riemannZeta (2 + t * I) * I).im :=
      congrArg Complex.im (intervalIntegral.integral_mul_const (μ := MeasureTheory.volume) I
        (fun t : ℝ => logDeriv riemannZeta (2 + t * I))).symm
    rw [Complex.sub_im, Complex.add_im, hmulI]
    have e1 : CB * Real.log c ≤ |CB| * Real.log c :=
      mul_le_mul_of_nonneg_right (le_abs_self CB) hlogc0
    have e2 : CB * Real.log T₂ ≤ |CB| * Real.log T₂ :=
      mul_le_mul_of_nonneg_right (le_abs_self CB) hlog₂0
    have t1 := abs_sub ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + c * I)).im
      + (∫ t in c..T₂, logDeriv riemannZeta (2 + t * I) * I).im)
      ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + T₂ * I)).im)
    have t2 := abs_add_le ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + c * I)).im)
      ((∫ t in c..T₂, logDeriv riemannZeta (2 + t * I) * I).im)
    linarith
  -- windows
  have hadd0 : (Ncount 0 T : ℝ) = (Ncount 0 c : ℝ) + (Ncount c T : ℝ) := by
    rw [Ncount_add (a := 0) (b := c) (c := T) (by linarith) (by linarith)]; push_cast; ring
  have hadd1 : (Ncount c T₂ : ℝ) = (Ncount c T : ℝ) + (Ncount T T₂ : ℝ) := by
    rw [Ncount_add (by linarith) hT₂a]; push_cast; ring
  have hwin : (Ncount T T₂ : ℝ) ≤ 2 * A₀ * Real.log T := by
    have hsub : Ncount T T₂ ≤ Ncount T (T + 1) := Ncount_mono le_rfl hT₂b
    calc (Ncount T T₂ : ℝ) ≤ (Ncount T (T + 1) : ℝ) := by exact_mod_cast hsub
      _ ≤ A₀ * Real.log (|T| + 3) := hA₀ T
      _ ≤ A₀ * (2 * Real.log T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [abs_of_pos (by linarith)]
          exact log_le_two_log (by linarith) (by nlinarith)
      _ = 2 * A₀ * Real.log T := by ring
  -- μ over [T, T₂]
  have hμsplit : (∫ t in c..T₂, mu t) = (∫ t in c..T, mu t) + ∫ t in T..T₂, mu t :=
    (intervalIntegral.integral_add_adjacent_intervals (hμc.intervalIntegrable _ _)
      (hμc.intervalIntegrable _ _)).symm
  have hμtail : |∫ t in T..T₂, mu t| ≤ 2 * CM * Real.log T := by
    have hbound : ∀ t ∈ Set.uIoc T T₂, ‖mu t‖ ≤ CM * Real.log (T + 4) := by
      intro t ht
      rw [Set.uIoc_of_le hT₂a] at ht
      rw [Real.norm_eq_abs]
      refine (hCM t (by linarith [ht.1])).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCM0.le
      exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at h
    have hlen : |T₂ - T| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlog4 : Real.log (T + 4) ≤ 2 * Real.log T := log_le_two_log (by linarith) (by nlinarith)
    calc |∫ t in T..T₂, mu t| ≤ CM * Real.log (T + 4) * |T₂ - T| := h
      _ ≤ CM * (2 * Real.log T) * 1 := by
          refine mul_le_mul ?_ hlen (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog4 hCM0.le
      _ = 2 * CM * Real.log T := by ring
  have hEm := hM T hTm'
  -- assemble
  have hkey : (Ncount 0 T : ℝ) - F T
      = (Ncount 0 c : ℝ) + (1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im
        + ((∫ t in c..T, mu t) - F T) + (∫ t in T..T₂, mu t) - (Ncount T T₂ : ℝ) := by
    rw [hμsplit] at h5
    linarith
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hπ1 : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hlogT₂ : Real.log T₂ ≤ 2 * Real.log T := log_le_two_log (by linarith) (by nlinarith)
  have hA : |(1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im|
      ≤ |CB| * Real.log c + 1 + 2 * |CB| * Real.log T := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
    have hfrac : (1:ℝ) / Real.pi ≤ 1 := by rw [div_le_one hπ]; exact hπ1
    have hX : 0 ≤ |CB| * Real.log c + Real.pi + |CB| * Real.log T₂ := by
      have := Real.log_nonneg h1c
      have := Real.log_nonneg (show (1:ℝ) ≤ T₂ by linarith)
      positivity
    calc (1 / Real.pi) * |(halfContour (logDeriv riemannZeta) c T₂).im|
        ≤ (1 / Real.pi) * (|CB| * Real.log c + Real.pi + |CB| * Real.log T₂) :=
          mul_le_mul_of_nonneg_left hζbound (by positivity)
      _ = (1 / Real.pi) * (|CB| * Real.log c + |CB| * Real.log T₂) + 1 := by
          field_simp
          ring
      _ ≤ 1 * (|CB| * Real.log c + |CB| * Real.log T₂) + 1 := by
          have := Real.log_nonneg h1c
          have := Real.log_nonneg (show (1:ℝ) ≤ T₂ by linarith)
          gcongr
      _ ≤ |CB| * Real.log c + 1 + 2 * |CB| * Real.log T := by
          have := mul_le_mul_of_nonneg_left hlogT₂ (abs_nonneg CB)
          linarith
  rw [hkey]
  have hNc : (0:ℝ) ≤ (Ncount 0 c : ℝ) := Nat.cast_nonneg _
  have hNw : (0:ℝ) ≤ (Ncount T T₂ : ℝ) := Nat.cast_nonneg _
  -- |a + b + d + e − f| ≤ a + |b| + |d| + |e| + f
  have hsum : |(Ncount 0 c : ℝ) + (1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im
        + ((∫ t in c..T, mu t) - F T) + (∫ t in T..T₂, mu t) - (Ncount T T₂ : ℝ)|
      ≤ (Ncount 0 c : ℝ) + |(1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im|
        + |(∫ t in c..T, mu t) - F T| + |∫ t in T..T₂, mu t| + (Ncount T T₂ : ℝ) := by
    rw [abs_le]
    constructor
    · have := neg_abs_le ((1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im)
      have := neg_abs_le ((∫ t in c..T, mu t) - F T)
      have := neg_abs_le (∫ t in T..T₂, mu t)
      linarith
    · have := le_abs_self ((1 / Real.pi) * (halfContour (logDeriv riemannZeta) c T₂).im)
      have := le_abs_self ((∫ t in c..T, mu t) - F T)
      have := le_abs_self (∫ t in T..T₂, mu t)
      linarith
  refine hsum.trans ?_
  have hKnn : 0 ≤ K := by
    have := Real.log_nonneg h1c
    positivity
  have hKlog : K ≤ K * Real.log T := le_mul_of_one_le_right hKnn hlogT
  have hMabs : |(∫ t in c..T, mu t) - F T| ≤ |M| := hEm.trans (le_abs_self M)
  have : (K + 3 * |CB| + 2 * CM + 2 * A₀) * Real.log T
      = K * Real.log T + 3 * |CB| * Real.log T + 2 * CM * Real.log T + 2 * A₀ * Real.log T := by
    ring
  rw [this]
  have hCBlog : 0 ≤ |CB| * Real.log T := by positivity
  linarith

/-- **The Riemann–von Mangoldt formula.** The number of zeros of the Riemann zeta function, counted
with multiplicity, in the critical strip with 0 < Im ρ ≤ T is
(T/2π) log(T/2π) − T/2π + O(log T). -/
theorem riemann_von_mangoldt : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ)
      - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi))|
      ≤ C * Real.log T := by
  obtain ⟨C, T₀, h⟩ := Ncount_zero_sub_F
  refine ⟨C, T₀, fun T hT => ?_⟩
  have hset : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}
      = zerosIn 0 T := by
    ext ρ
    simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
  have hN : (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
    rw [hset]; rfl
  rw [hN]
  have hF : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) = F T := by
    unfold F; ring
  rw [hF]
  exact h T hT

end LeanClassics.RvM
