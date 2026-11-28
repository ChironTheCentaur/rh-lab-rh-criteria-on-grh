/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/NormSqCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
A criterion in terms of ∑ 1/|ρ|². Over the nontrivial zeros ρ = β + iγ of ζ (0 < β < 1, both signs of γ),
counted with multiplicity m_ρ,

  ∑ m_ρ/|ρ|² = 2 + γ_E − log 4π + ½ ∑ m_ρ (1 − 2β)² / (|ρ|² |1 − ρ|²),

so ∑ m_ρ/|ρ|² ≥ 2 + γ_E − log 4π (≈ 0.0461914), with equality if and only if RH holds
(γ_E = Euler's constant).

Proof: m/|ρ|² = m β/|ρ|² + m(1−β)/|ρ|². The first sums to Davenport's constant 1 + γ_E/2 − ½ log 4π
(`LeanClassics.ZeroSum.hasSum_re_inv_zeros`). Pairing ρ with its reflection 1 − ρ̄ (same multiplicity),
the difference of the two parts sums to half of ∑ m(1−2β)(1/|ρ|² − 1/|1−ρ|²) = ∑ m(1−2β)²/(|ρ|²|1−ρ|²),
using |1−ρ|² − |ρ|² = 1 − 2β.
-/
import LeanClassics.ZeroSumConstant
import LeanClassics.PsiCriterion

open Complex

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- The constant 2 + γ_E − log 4π. -/
abbrev κ : ℝ := 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)

lemma normSq_pos_of_carrier (ρ : C) : 0 < Complex.normSq (ρ : ℂ) := by
  have h := ρ.2.2.1
  rw [Complex.normSq_pos]; intro h0; rw [h0] at h; simp at h

lemma normSq_one_sub_pos_of_carrier (ρ : C) : 0 < Complex.normSq (1 - (ρ : ℂ)) := by
  have h := ρ.2.2.2
  rw [Complex.normSq_pos]; intro h0
  have := congrArg Complex.re h0; simp at this; linarith

lemma mult_pos (ρ : C) : 0 < (zeroMult (ρ : ℂ) : ℝ) := by
  have := zetaZeroConfig.one_le_mult ρ ρ.2
  exact_mod_cast this

/-- ∑ m_ρ / |ρ|² converges. -/
lemma summable_s : Summable (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ)) := by
  have hS := (Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left 3
  have hfin : {ρ : C | |(ρ : ℂ).im| < 1}.Finite := by
    have := (zetaZeroConfig.finite_window (-1) 1).preimage (f := fun ρ : C => (ρ : ℂ))
      Subtype.val_injective.injOn
    refine this.subset (fun ρ hρ => ?_)
    simp only [Set.mem_ofPred_eq] at hρ
    have := abs_lt.mp hρ
    exact ⟨ρ.2, by simp; constructor <;> linarith⟩
  refine Summable.of_norm_bounded_eventually hS ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset (fun ρ hρ => ?_)
  simp only [Set.mem_ofPred_eq] at hρ ⊢
  by_contra h1
  push Not at h1
  apply hρ
  have hm := mult_pos ρ
  have hn := normSq_pos_of_carrier ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hg : Complex.normSq (gammaOf (ρ : ℂ)) = Complex.normSq ((ρ : ℂ) - 1 / 2) := by
    simp [gammaOf]
  rw [hg]
  have hβ0 := ρ.2.2.1
  have hβ1 := ρ.2.2.2
  have hγ : 1 ≤ (ρ : ℂ).im ^ 2 := by nlinarith [abs_nonneg (ρ : ℂ).im, sq_abs (ρ : ℂ).im]
  have hle : 1 + Complex.normSq ((ρ : ℂ) - 1 / 2) ≤ 3 * Complex.normSq (ρ : ℂ) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    norm_num
    nlinarith
  have hN : 0 < 1 + Complex.normSq ((ρ : ℂ) - 1 / 2) := by
    have := Complex.normSq_nonneg ((ρ : ℂ) - 1 / 2); linarith
  calc (zeroMult (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ)
      ≤ (zeroMult (ρ : ℂ) : ℝ) / ((1 + Complex.normSq ((ρ : ℂ) - 1 / 2)) / 3) :=
        div_le_div_of_nonneg_left hm.le (by positivity) (by linarith)
    _ = 3 * ((zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq ((ρ : ℂ) - 1 / 2))) := by
        field_simp

/-- The defect term m_ρ (1 − 2β)² / (|ρ|² |1 − ρ|²). -/
def q (ρ : ℂ) : ℝ :=
  (zeroMult ρ : ℝ) * (1 - 2 * ρ.re) ^ 2 / (Complex.normSq ρ * Complex.normSq (1 - ρ))

lemma q_nonneg (ρ : C) : 0 ≤ q ρ := by
  have := normSq_pos_of_carrier ρ
  have := normSq_one_sub_pos_of_carrier ρ
  unfold q; positivity

lemma normSq_one_sub_conj (ρ : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) ρ) = Complex.normSq (1 - ρ) := by
  rw [show (1 : ℂ) - (starRingEnd ℂ) ρ = (starRingEnd ℂ) (1 - ρ) by simp, Complex.normSq_conj]

/-- The identity ∑ m/|ρ|² = κ + ½ ∑ q, over the carrier. -/
lemma hasSum_s_carrier :
    Summable (fun ρ : C => q ρ) ∧
    HasSum (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ))
      (κ + 1 / 2 * ∑' ρ : C, q ρ) := by
  let m : C → ℝ := fun ρ => (zeroMult (ρ : ℂ) : ℝ)
  let N : C → ℝ := fun ρ => Complex.normSq (ρ : ℂ)
  let N' : C → ℝ := fun ρ => Complex.normSq (1 - (ρ : ℂ))
  let β : C → ℝ := fun ρ => (ρ : ℂ).re
  let c : ℝ := 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2
  let d : C → ℝ := fun ρ => m ρ * (β ρ / N ρ)
  let t : C → ℝ := fun ρ => m ρ * ((1 - β ρ) / N ρ)
  let e : C → ℝ := fun ρ => m ρ * (β ρ / N' ρ)
  let f : C → ℝ := fun ρ => m ρ * ((1 - β ρ) / N' ρ)
  have hNp : ∀ ρ, 0 < N ρ := normSq_pos_of_carrier
  have hN'p : ∀ ρ, 0 < N' ρ := normSq_one_sub_pos_of_carrier
  have hmp : ∀ ρ, 0 < m ρ := mult_pos
  have hβ0 : ∀ ρ, 0 < β ρ := fun ρ => ρ.2.2.1
  have hβ1 : ∀ ρ, β ρ < 1 := fun ρ => ρ.2.2.2
  have hS := summable_s
  have hd : HasSum d c := by
    refine (hasSum_re_inv_zeros.congr_fun ?_ : _)
    intro ρ
    simp only [d, m, β, N, one_div, Complex.inv_re]
    rfl
  have hds : Summable d := hd.summable
  have hts : Summable t := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hS
    · simp only [t]
      exact mul_nonneg (hmp ρ).le (div_nonneg (by linarith [hβ1 ρ]) (hNp ρ).le)
    · simp only [t, m, N]
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (hNp ρ).le
      have := hmp ρ; have := hβ0 ρ
      nlinarith
  -- the reflection R ρ = 1 − ρ̄
  have hR : ∀ ρ : C, (reflectEquiv ρ : ℂ) = 1 - (starRingEnd ℂ) (ρ : ℂ) := fun ρ => rfl
  have hmR : ∀ ρ : C, m (reflectEquiv ρ) = m ρ := fun ρ => by
    simp only [m, hR]
    have hm : zeroMult (reflect (ρ : ℂ)) = zeroMult ρ := zetaZeroConfig.mult_reflect ρ ρ.2
    rw [show (1 : ℂ) - (starRingEnd ℂ) (ρ : ℂ) = reflect ρ from rfl, hm]
  have hβR : ∀ ρ : C, β (reflectEquiv ρ) = 1 - β ρ := fun ρ => by
    simp only [β, hR]; simp
  have hNR : ∀ ρ : C, N (reflectEquiv ρ) = N' ρ := fun ρ => by
    simp only [N, N', hR]
    rw [normSq_one_sub_conj]
  have hte : ∀ ρ, t (reflectEquiv ρ) = e ρ := fun ρ => by
    simp only [t, e, hmR, hβR, hNR]; ring
  have hdf : ∀ ρ, d (reflectEquiv ρ) = f ρ := fun ρ => by
    simp only [d, f, hmR, hβR, hNR]
  have hes : Summable e := ((Equiv.summable_iff reflectEquiv).mpr hts).congr hte
  have hfs : Summable f := ((Equiv.summable_iff reflectEquiv).mpr hds).congr hdf
  have hte' : ∑' ρ, t ρ = ∑' ρ, e ρ := by
    rw [← Equiv.tsum_eq reflectEquiv t]; exact tsum_congr hte
  have hdf' : ∑' ρ, d ρ = ∑' ρ, f ρ := by
    rw [← Equiv.tsum_eq reflectEquiv d]; exact tsum_congr hdf
  have hqeq : ∀ ρ : C, q ρ = t ρ - d ρ + (e ρ - f ρ) := fun ρ => by
    have h1 : N' ρ - N ρ = 1 - 2 * β ρ := by
      simp only [N', N, β, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im]
      ring
    have hn := hNp ρ; have hn' := hN'p ρ
    simp only [q, t, d, e, f]
    show m ρ * (1 - 2 * β ρ) ^ 2 / (N ρ * N' ρ) = _
    field_simp
    rw [show (1 - 2 * β ρ) ^ 2 = (1 - 2 * β ρ) * (N' ρ - N ρ) by rw [h1]; ring]
    ring
  have hqs : Summable (fun ρ : C => q ρ) :=
    ((hts.sub hds).add (hes.sub hfs)).congr (fun ρ => (hqeq ρ).symm)
  refine ⟨hqs, ?_⟩
  have hqt : ∑' ρ : C, q ρ = 2 * (∑' ρ, t ρ - ∑' ρ, d ρ) := by
    rw [tsum_congr hqeq, (hts.sub hds).tsum_add (hes.sub hfs), hts.tsum_sub hds,
      hes.tsum_sub hfs, ← hte', ← hdf']
    ring
  have hsplit : (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ))
      = fun ρ => d ρ + t ρ := by
    funext ρ
    simp only [d, t, m, N, β]
    have := hNp ρ
    field_simp
    ring
  rw [hsplit]
  have hsum := hd.add hts.hasSum
  convert hsum using 1
  rw [hqt, hd.tsum_eq]
  simp only [κ, c]
  ring

lemma rh_iff_q_zero : RiemannHypothesis ↔ ∀ ρ : C, q ρ = 0 := by
  constructor
  · intro hRH ρ
    have hre : (ρ : ℂ).re = 1 / 2 := by
      refine hRH ρ ρ.2.1 ?_ ?_
      · rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        have h0 := ρ.2.2.1
        simp at this
        rw [this] at h0
        linarith [n.cast_nonneg (α := ℝ)]
      · intro h; have := ρ.2.2.2; rw [h] at this; simp at this
    simp [q, hre]
  · intro h
    refine LeanClassics.Psi.rh_of_no_zeros fun s hs hs1 hz => ?_
    rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    have hmem : s ∈ zetaZeroConfig.carrier := ⟨hz, by linarith, h1⟩
    have hq := h ⟨s, hmem⟩
    have hm := mult_pos ⟨s, hmem⟩
    have hn := normSq_pos_of_carrier ⟨s, hmem⟩
    have hn' := normSq_one_sub_pos_of_carrier ⟨s, hmem⟩
    simp only [q] at hq
    rw [div_eq_zero_iff] at hq
    rcases hq with hq | hq
    · rcases mul_eq_zero.mp hq with hq | hq
      · simp at hm; exact absurd hq (by positivity)
      · have : 1 - 2 * s.re = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hq
        linarith
    · exact absurd hq (by positivity)

/-- **∑ m_ρ/|ρ|² = 2 + γ − log 4π + ½ ∑ m_ρ(1−2β)²/(|ρ|²|1−ρ|²)** over the nontrivial zeros (both summable). -/
theorem hasSum_mult_div_normSq :
    HasSum (fun ρ : StripZero => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / Complex.normSq ρ.1)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) +
        1 / 2 * ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) *
          (1 - 2 * ρ.1.re) ^ 2 / (Complex.normSq ρ.1 * Complex.normSq (1 - ρ.1))) :=
  hasSum_s_carrier.2

/-- **RH ⇔ ∑ m_ρ/|ρ|² = 2 + γ − log 4π** over the nontrivial zeros of ζ. -/
theorem riemannHypothesis_iff_tsum_mult_div_normSq :
    RiemannHypothesis ↔
      ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / Complex.normSq ρ.1
        = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  obtain ⟨hqs, hH⟩ := hasSum_s_carrier
  have hT : ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / Complex.normSq ρ.1
      = κ + 1 / 2 * ∑' ρ : C, q ρ := hH.tsum_eq
  rw [hT, rh_iff_q_zero]
  have hiff : (∑' ρ : C, q ρ = 0) ↔ ∀ ρ : C, q ρ = 0 := by
    constructor
    · intro h0
      have := (hasSum_zero_iff_of_nonneg (fun ρ => q_nonneg ρ)).mp (h0 ▸ hqs.hasSum)
      exact fun ρ => congrFun this ρ
    · intro h; rw [tsum_congr h, tsum_zero]
  rw [← hiff]
  constructor
  · intro h; rw [h]; simp
  · intro h; simp only [κ] at h; linarith

end LeanClassics.ZeroSum
