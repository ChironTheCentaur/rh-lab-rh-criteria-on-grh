/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCWeilBridge.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import LeanClassics.FCWeilArch
import LeanClassics.WeilConverse
import LeanClassics.FCRHDefs

/-!
# Bridge from zeta23's Weil distribution to formal-conjectures' Weil factors

For `k ∈ C²_c(ℝ, ℂ)`:

  `weilDistribution k = h(i/2) + h(−i/2) − primeC k − archC k`             (`weilDistribution_eq`)

where `h = paperFT k`, `primeC k = Σ_n Λ(n) n^{−1/2} (k(log n) + k(−log n))` and `archC` is FC's `weilArchimedean`
with complex values (`LeanClassics.FCWeilArch`). For a real-valued `G`:

* `archC (G : ℂ) = weilArchimedean G`                                       (`archC_ofReal`)
* `primeC (G : ℂ) = Σ' p : Nat.Primes, weilNonArchimedean p G`              (`primeC_ofReal`)
* `paperFT (G : ℂ) (±i/2) = ∫ G(x) e^{∓x/2}`                                (`paperFT_ofReal_I_half`, `..._neg`)
* `weilSquare (g : ℂ) = (g ⋆ g(−·) : ℂ)`                                     (`weilSquare_ofReal`)

`weilArchimedean`, `weilNonArchimedean`, `IsTestFunction` are the verbatim copies in `LeanClassics.FCRHDefs`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real Convolution

namespace LeanClassics.FCWeilBridge

open Zeta23 Zeta23.EF LeanClassics.FCWeilArch LeanClassics.Weil
open LeanClassics.FCRH.RiemannHypothesis (weilArchimedean weilNonArchimedean IsTestFunction)

/-- The prime term of zeta23's `literatureRHS`. -/
def primeC (k : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))

/-- **The explicit formula's arithmetic side, in FC's Weil factors.** -/
theorem weilDistribution_eq {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    weilDistribution k = paperFT k (I / 2) + paperFT k (-I / 2) - primeC k - archC k := by
  rw [weilDistribution, literatureRHS, gammaTerm_eq_neg_archC hk2 hkc, primeC]
  ring

/-! ### Real-valued functions -/

lemma archC_ofReal (G : ℝ → ℝ) : archC (fun x => (G x : ℂ)) = (weilArchimedean G : ℂ) := by
  rw [archC, weilArchimedean]
  conv_rhs => rw [Complex.ofReal_add, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  rfl

lemma paperFT_ofReal_I_half (G : ℝ → ℝ) :
    paperFT (fun x => (G x : ℂ)) (I / 2) = ((∫ x, G x * Real.exp (-x / 2) : ℝ) : ℂ) := by
  rw [paperFT, ← integral_complex_ofReal]
  congr 1; ext u
  have : I * (I / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, ← Complex.ofReal_exp]
  push_cast; ring

lemma paperFT_ofReal_neg_I_half (G : ℝ → ℝ) :
    paperFT (fun x => (G x : ℂ)) (-I / 2) = ((∫ x, G x * Real.exp (x / 2) : ℝ) : ℂ) := by
  rw [paperFT, ← integral_complex_ofReal]
  congr 1; ext u
  have : I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, ← Complex.ofReal_exp]
  push_cast; ring

lemma isTestFunction_iff (G : ℝ → ℝ) :
    IsTestFunction G ↔ paperFT (fun x => (G x : ℂ)) (I / 2) = 0 ∧ paperFT (fun x => (G x : ℂ)) (-I / 2) = 0 := by
  rw [paperFT_ofReal_I_half, paperFT_ofReal_neg_I_half, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero,
    IsTestFunction, and_comm]

/-! ### The prime sum -/

/-- `Λ(n) n^{−1/2} (G(log n) + G(−log n))` has finite support when `G` does. -/
lemma primeTerm_finite {G : ℝ → ℝ} (hG : HasCompactSupport G) :
    ∃ N : ℕ, ∀ n, N ≤ n → ArithmeticFunction.vonMangoldt n / Real.sqrt n * (G (Real.log n) + G (-Real.log n)) = 0 := by
  obtain ⟨R, hR⟩ := hG.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp R)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : Real.exp R < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hpos : (0 : ℝ) < n := (Real.exp_pos R).trans hn'
  have hlog : R < Real.log n := by rw [Real.lt_log_iff_exp_lt hpos]; exact hn'
  have hz : ∀ y : ℝ, R < |y| → G y = 0 := by
    intro y hy
    by_contra h
    have := hR (subset_tsupport G h)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  rw [hz _ (lt_of_lt_of_le hlog (le_abs_self _)),
    hz _ (by rw [abs_neg]; exact lt_of_lt_of_le hlog (le_abs_self _))]
  ring

/-- **The prime sum, reindexed over prime powers** (FC's `weilNonArchimedean`). -/
theorem primeSum_eq {G : ℝ → ℝ} (hG : HasCompactSupport G) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (G (Real.log n) + G (-Real.log n))
      = ∑' p : Nat.Primes, weilNonArchimedean p G := by
  set a : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * (G (Real.log n) + G (-Real.log n)) with ha
  obtain ⟨N, hN⟩ := primeTerm_finite hG
  set i : Nat.Primes × ℕ → ℕ := fun q => (q.1 : ℕ) ^ (q.2 + 1) with hi
  have hinj : Function.Injective i := by
    rintro ⟨p, m⟩ ⟨q, n⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.2 q.2 h
    exact Prod.ext (Subtype.ext h1) h2
  have hsupp : Function.support a ⊆ Set.range i := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0; apply hn; simp only [ha, h0, zero_div, zero_mul]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
    exact ⟨(⟨p, hp⟩, m), by simp [hi]⟩
  rw [← hinj.tsum_eq hsupp]
  -- finitely many nonzero terms over `Primes × ℕ`
  have hfin : ∀ q ∉ (Finset.range N).preimage i hinj.injOn, a (i q) = 0 := by
    intro q hq
    rw [Finset.mem_preimage, Finset.mem_range, not_lt] at hq
    exact hN _ hq
  have hsum : Summable fun q => a (i q) := summable_of_ne_finset_zero hfin
  rw [hsum.tsum_prod' (fun p => (hsum.comp_injective (Prod.mk_right_injective p)))]
  refine tsum_congr fun p => ?_
  rw [weilNonArchimedean, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hp := p.2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [ha, hi]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero m),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog : Real.log ((((p : ℕ) ^ (m + 1) : ℕ) : ℝ)) = ((m : ℝ) + 1) * Real.log p := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hsqrt : Real.sqrt ((((p : ℕ) ^ (m + 1) : ℕ) : ℝ)) = Real.exp (((m : ℝ) + 1) * Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast pow_pos hp.pos _), hlog]
    ring_nf
  rw [hlog, hsqrt, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

lemma primeC_ofReal {G : ℝ → ℝ} (hG : HasCompactSupport G) :
    primeC (fun x => (G x : ℂ)) = ((∑' p : Nat.Primes, weilNonArchimedean p G : ℝ) : ℂ) := by
  rw [← primeSum_eq hG, primeC, Complex.ofReal_tsum]
  push_cast
  rfl

/-! ### `f ⋆ f̃` for real `f` is FC's `g ⋆ g(−·)` -/

lemma weilTest_ofReal (a b : ℝ → ℝ) (x : ℝ) :
    weilTest (fun u => (a u : ℂ)) (fun u => (b u : ℂ)) x = ((∫ t, a t * b (t - x) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [weilTest, convolution_def, ContinuousLinearMap.mul_apply', tilde, neg_sub, Complex.conj_ofReal]
  push_cast
  rfl

lemma conv_neg_apply (g : ℝ → ℝ) (x : ℝ) : (g ⋆ fun y => g (-y)) x = ∫ t, g t * g (t - x) := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]

lemma weilSquare_ofReal (g : ℝ → ℝ) :
    weilSquare (fun u => (g u : ℂ)) = fun x => (((g ⋆ fun y => g (-y)) x : ℝ) : ℂ) := by
  funext x
  rw [weilSquare, weilTest_ofReal, conv_neg_apply]

end LeanClassics.FCWeilBridge
