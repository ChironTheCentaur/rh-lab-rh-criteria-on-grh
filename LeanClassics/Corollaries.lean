/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Corollaries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Corollaries of Riemann–von Mangoldt (LeanClassics.RvM) and zeta23's Theorem A.

* `zeroCount_isEquivalent`: N(T) ~ (T/2π) log T (the asymptotic form of von Mangoldt's formula).
* `selberg_positive_proportion`: Selberg (1942): the number of zeros on the critical line with
  0 < Im ρ ≤ T is at least c·T·log T for some c > 0 and all large T. (Hardy–Littlewood's
  N₀(T) ≫ T (1921) follows a fortiori.) Here c = 1/(12π), from N₀* ≥ (1/3)·N and N ≥ (T log T)/(4π).

Statements use only Mathlib's `riemannZeta`, `analyticOrderAt`, `finsum` and `Set.ncard`.
-/
import LeanClassics.RiemannVonMangoldt
import Zeta23.Unconditional

open Filter Asymptotics
open Zeta23

noncomputable section

namespace LeanClassics.RvM

/-- (T/2π) log T. -/
def G (T : ℝ) : ℝ := T / (2 * Real.pi) * Real.log T

lemma Ncount_sub_F_isBigO : (fun T => (Ncount 0 T : ℝ) - F T) =O[atTop] Real.log := by
  obtain ⟨C, T₀, h⟩ := Ncount_zero_sub_F
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 1] with T hT h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
  exact h T hT

lemma G_eq (T : ℝ) : G T = (1 / (2 * Real.pi)) * (T * Real.log T) := by
  unfold G; ring

lemma log_isLittleO_G : Real.log =o[atTop] G := by
  have h := (isLittleO_const_id_atTop (1 : ℝ)).mul_isBigO (isBigO_refl Real.log atTop)
  have h' := h.const_mul_right (c := 1 / (2 * Real.pi)) (by positivity)
  refine (h'.congr_left (fun T => by simp)).congr_right (fun T => ?_)
  rw [G_eq]; simp

lemma F_sub_G_isLittleO : (fun T => F T - G T) =o[atTop] G := by
  have h := (isBigO_refl (fun T : ℝ => T) atTop).mul_isLittleO
    (Real.isLittleO_const_log_atTop (c := -(Real.log (2 * Real.pi) + 1)))
  have h' := h.const_mul_left (1 / (2 * Real.pi))
  have h'' := h'.const_mul_right (c := 1 / (2 * Real.pi)) (by positivity)
  refine (h''.congr' ?_ (Eventually.of_forall fun T => ?_))
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    rw [F, G, Real.log_div hT.ne' hπ]; ring
  · rw [G_eq]

/-- **N(T) ~ (T/2π) log T.** -/
theorem zeroCount_isEquivalent :
    IsEquivalent atTop
      (fun T : ℝ => ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ))
      (fun T => T / (2 * Real.pi) * Real.log T) := by
  have hset : ∀ T : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
    intro T
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T} = zerosIn 0 T := by
      ext ρ; simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  simp only [hset]
  show (fun T => (Ncount 0 T : ℝ) - G T) =o[atTop] G
  have := (Ncount_sub_F_isBigO.trans_isLittleO log_isLittleO_G).add F_sub_G_isLittleO
  exact this.congr_left (fun T => by ring)

/-- **Selberg's theorem (positive proportion, 1942).** For all large T the number of zeros of the
Riemann zeta function on the critical line with 0 < Im ρ ≤ T is at least T·log T / (12π). -/
theorem selberg_positive_proportion : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    T * Real.log T / (12 * Real.pi) ≤
      ({s : ℂ | riemannZeta s = 0 ∧ s.re = 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T}.ncard : ℝ) := by
  have hlo : (fun T => (Ncount 0 T : ℝ) - G T) =o[atTop] G :=
    (Ncount_sub_F_isBigO.trans_isLittleO log_isLittleO_G).add F_sub_G_isLittleO
      |>.congr_left (fun T => by ring)
  obtain ⟨T₁, hA⟩ := thmA₀_cumulative (1 / 3) (by norm_num)
  obtain ⟨T₂, hT₂⟩ := (hlo.bound (by norm_num : (0:ℝ) < 1 / 2) |>.and
    (eventually_ge_atTop (1:ℝ))).exists_forall_of_atTop
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have h1 := hA T (le_trans (le_max_left _ _) hT)
  obtain ⟨h2, hT1⟩ := hT₂ T (le_trans (le_max_right _ _) hT)
  have hG : 0 ≤ G T := by
    unfold G; have := Real.log_nonneg hT1; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG] at h2
  have h3 : G T / 2 ≤ (Ncount 0 T : ℝ) := by
    have := neg_abs_le ((Ncount 0 T : ℝ) - G T); linarith
  have hset : {s : ℂ | riemannZeta s = 0 ∧ s.re = 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T}
      = zerosIn 0 T ∩ {ρ | ρ.re = 1 / 2} := by
    ext s
    simp only [zerosIn, IsNontrivialZero, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hre, him, hle⟩
      exact ⟨⟨⟨hz, by rw [hre]; norm_num, by rw [hre]; norm_num⟩, him, hle⟩, hre⟩
    · rintro ⟨⟨⟨hz, -, -⟩, him, hle⟩, hre⟩
      exact ⟨hz, hre, him, hle⟩
  rw [hset]
  change T * Real.log T / (12 * Real.pi) ≤ (N0star 0 T : ℝ)
  have hGe : T * Real.log T / (12 * Real.pi) = (1 / 3) * (G T / 2) := by
    unfold G; field_simp; ring
  rw [hGe]
  have : (2 / 3 - 1 / 3 : ℝ) = 1 / 3 := by norm_num
  rw [this] at h1
  nlinarith

end LeanClassics.RvM
