/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCLi.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
The formal-conjectures statements and definitions in this file are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannHypothesisEquivalents.lean at commit 9097e2f9
(Copyright The Formal Conjectures Authors, Apache License, Version 2.0); the pinned file is in controls/fc_pin/.
-/
import LeanClassics.FCRHDefs
import LeanClassics.LiGeneral

/-!
# formal-conjectures' `li_criterion`, proved for its exact statement

formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (pin 9097e2f9) states

```
theorem li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n
```

with `lambda n = ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re`, the sum over the zeros of ζ in the
strip with **positive imaginary part**, each counted **once** (a set, so no multiplicity), with weight 2. The
statement below is that text verbatim (checked by `scripts/fc_verbatim_check.py`); `RiemannHypothesis` is Mathlib's.

It differs from our `LeanClassics.Li.liCoeff` (sum over all strip zeros with multiplicity `m_ρ`) in three ways, none
of which needs new analysis, because Bombieri–Lagarias for a general family (`LiGeneral.blSum_pos`,
`LiGeneral.exists_blSum_neg`) takes any weights `≥ 1`:

* the family is `nontrivialPosZeros` with weight `2`: `lambda n = blSum (fun _ => 2) (·.1) n` by `rfl`;
* summability of `2/|ρ|²` and finiteness of each disc come from the strip-zero versions through the injection
  `toStrip : nontrivialPosZeros → StripZero` (weights `1 ≤ m_ρ`);
* the family must still contain a zero off the line when RH fails, and a zero with `(1 − 1/ρ)ⁿ ≠ 1` when it holds:
  a strip zero with negative imaginary part is replaced by its conjugate (`Zeta23.riemannZeta_conj`), and there are
  no real zeros in `(0, 1)` (`RealZeros.riemannZeta_ne_zero_of_mem_Ioo`).

Note `lambda n` is a `tsum`, which is `0` for a non-summable family; the RH direction proves `0 < lambda n`
through `blSum_pos`, which establishes summability (`summable_bl`), so nothing is vacuous.

Not proved here: `li_criterion_rhs` (`∀ n > 0, 0 < lambda n` with no hypothesis) is equivalent to RH; it is only
available by applying `li_criterion` to grh-lean's `riemannHypothesis` (label RESTS_ON_GRH, package
`problems/rests_on_grh`).
-/

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens_li
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

open scoped ComplexConjugate
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

noncomputable section

namespace RiemannHypothesis

/-- A zero in `nontrivialPosZeros` as a strip zero. -/
def toStrip (ρ : nontrivialPosZeros) : StripZero := ⟨ρ.1, ρ.2.2.2.2, ρ.2.1, ρ.2.2.1⟩

lemma toStrip_injective : Function.Injective toStrip := fun a b h => by
  have e : (toStrip a).1 = (toStrip b).1 := congrArg Subtype.val h
  exact Subtype.ext e

lemma lambda_eq_blSum (n : ℕ) :
    lambda n = LiGeneral.blSum (fun _ : nontrivialPosZeros => (2 : ℝ)) (fun ρ => ρ.1) n := rfl

lemma posZero_ne_zero (ρ : nontrivialPosZeros) : ρ.1 ≠ 0 := Li.ne_zero (toStrip ρ)

lemma abs_re_le_one (ρ : nontrivialPosZeros) : |ρ.1.re| ≤ 1 := by
  have h0 := ρ.2.1
  have h1 := ρ.2.2.1
  rw [abs_le]; constructor <;> linarith

lemma summable_two_div_normSq :
    Summable fun ρ : nontrivialPosZeros => (2 : ℝ) / Complex.normSq ρ.1 := by
  have hS : Summable fun τ : StripZero => 1 / Complex.normSq τ.1 :=
    Summable.of_nonneg_of_le (fun τ => by have := Complex.normSq_nonneg τ.1; positivity)
      (fun τ => div_le_div_of_nonneg_right (Li.one_le_mult τ) (Complex.normSq_nonneg τ.1))
      Li.summable_mult_div_normSq
  have hT := (hS.comp_injective toStrip_injective).mul_left 2
  refine hT.congr fun ρ => ?_
  simp only [Function.comp_apply, toStrip]
  ring

lemma finite_norm_lt (R : ℝ) : {ρ : nontrivialPosZeros | ‖ρ.1‖ < R}.Finite :=
  ((Li.finite_norm_lt R).preimage toStrip_injective.injOn).subset fun _ h => h

/-- Every strip zero, or its conjugate, lies in `nontrivialPosZeros`. -/
lemma exists_pos_of_strip (τ : StripZero) :
    ∃ ρ : nontrivialPosZeros, ρ.1 = τ.1 ∨ ρ.1 = conj τ.1 := by
  obtain ⟨s, hz, h0, h1⟩ := τ
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at h1; exact lt_irrefl _ h1
  rcases lt_trichotomy s.im 0 with him | him | him
  · refine ⟨⟨conj s, ?_⟩, Or.inr rfl⟩
    refine ⟨by rwa [Complex.conj_re], by rwa [Complex.conj_re], by rw [Complex.conj_im]; linarith, ?_⟩
    rw [Zeta23.riemannZeta_conj hs1, hz, map_zero]
  · exfalso
    have e : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [e] at hz
    exact RealZeros.riemannZeta_ne_zero_of_mem_Ioo h0 h1 hz
  · exact ⟨⟨s, h0, h1, him, hz⟩, Or.inl rfl⟩

/-- Under RH every zero in the family is on the line. -/
lemma re_of_RH (hRH : _root_.RiemannHypothesis) (ρ : nontrivialPosZeros) : ρ.1.re = 1 / 2 :=
  Li.re_of_RH hRH (toStrip ρ)

/-- For `n ≥ 1` some `ρ ∈ nontrivialPosZeros` has `(1 − 1/ρ)ⁿ ≠ 1`. -/
lemma exists_pow_ne_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ ρ : nontrivialPosZeros, (1 - 1 / ρ.1) ^ n ≠ 1 := by
  obtain ⟨τ, hτ⟩ := Li.exists_pow_ne_one hn
  obtain ⟨ρ, hρ | hρ⟩ := exists_pos_of_strip τ
  · exact ⟨ρ, by rw [hρ]; exact hτ⟩
  · refine ⟨ρ, ?_⟩
    rw [hρ]
    intro h
    apply hτ
    have h' := congrArg conj h
    simp only [map_pow, map_sub, map_one, map_div₀, Complex.conj_conj] at h'
    exact h'

/-- Off RH, some zero in the family has `Re ρ < 1/2`. -/
lemma exists_re_lt_of_not_RH (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ ρ : nontrivialPosZeros, ρ.1.re < 1 / 2 := by
  have hneg : ∃ τ : StripZero, τ.1.re < 1 / 2 := by
    by_contra hcon
    push Not at hcon
    apply hRH
    intro s hs htriv hs1
    have hstrip : 0 < s.re ∧ s.re < 1 := by
      rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
      · exact absurd h htriv
      · exact ⟨h.1, h.2.1⟩
    have hmem := zetaZeroConfig.reflect_mem s ⟨hs, hstrip⟩
    have hrefl : (reflect s).re = 1 - s.re := by
      show (1 - (starRingEnd ℂ) s).re = 1 - s.re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    have h1 : 1 / 2 ≤ s.re := hcon ⟨s, hs, hstrip⟩
    have h2 : 1 / 2 ≤ (reflect s).re := hcon ⟨reflect s, hmem⟩
    rw [hrefl] at h2
    linarith
  obtain ⟨τ, hτ⟩ := hneg
  obtain ⟨ρ, hρ | hρ⟩ := exists_pos_of_strip τ
  · exact ⟨ρ, by rw [hρ]; exact hτ⟩
  · exact ⟨ρ, by rw [hρ, Complex.conj_re]; exact hτ⟩

/-- RH ⇒ `0 < lambda n` for every `n ≥ 1`. -/
theorem lambda_pos_of_RH (hRH : _root_.RiemannHypothesis) {n : ℕ} (hn : 1 ≤ n) : 0 < lambda n := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_pow_ne_one hn
  rw [lambda_eq_blSum]
  exact LiGeneral.blSum_pos (fun _ => one_le_two) posZero_ne_zero (re_of_RH hRH) abs_re_le_one
    summable_two_div_normSq finite_norm_lt hρ₀

/-- Off RH, `lambda n < 0` for arbitrarily large `n`. -/
theorem exists_lambda_neg (hRH : ¬ _root_.RiemannHypothesis) (L : ℕ) : ∃ n ≥ L, lambda n < 0 := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_re_lt_of_not_RH hRH
  obtain ⟨n, hn, hneg⟩ := LiGeneral.exists_blSum_neg (m := fun _ : nontrivialPosZeros => (2 : ℝ))
    (fun _ => one_le_two) posZero_ne_zero abs_re_le_one summable_two_div_normSq finite_norm_lt hρ₀ L
  exact ⟨n, hn, by rw [lambda_eq_blSum]; exact hneg⟩

-- FC-VERBATIM-BEGIN li_criterion
theorem li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n := by
-- FC-VERBATIM-END
  refine ⟨fun hRH n hn => lambda_pos_of_RH hRH hn, fun h => ?_⟩
  by_contra hRH
  obtain ⟨n, hn, hneg⟩ := exists_lambda_neg hRH 1
  exact absurd (h n hn) (not_lt.2 hneg.le)

end RiemannHypothesis

end

end LeanClassics.FCRH
