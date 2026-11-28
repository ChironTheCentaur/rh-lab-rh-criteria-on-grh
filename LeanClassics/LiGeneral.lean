/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiGeneral.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import LeanClassics.LiCriterion
import LeanClassics.RealZeros

/-
Sekatskii's generalized Li criterion (S. K. Sekatskii, "Generalized Bombieri–Lagarias' theorem and
generalized Li's criterion", arXiv:1304.7895v3, Theorem 1, read 2026-10-25; the arXiv text gives the journal
version as "Ukrainian Math. J., 64, 371-383, 2014", not checked against the journal): for every real a ≠ 1/2,

  RH  ⇔  k_{n,a} ≥ 0 for every n ≥ 1,    k_{n,a} = ∑_ρ m_ρ Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ),

the sum over the distinct nontrivial zeros ρ of ζ (0 < Re ρ < 1) with multiplicity
m_ρ = `(analyticOrderAt riemannZeta ρ).toNat`. a = 1 is Li's criterion (`liCoeffGen_one`:
k_{n,1} = λ_n). As in `LiCriterion.lean`, k_{n,a} is defined as the absolutely convergent sum of the
REAL parts; Sekatskii sums 1 − (…)ⁿ with conjugate zeros paired, which is the same real number.
The strict form (k_{n,a} > 0 for every n ≥ 1) is `riemannHypothesis_iff_liCoeffGen_pos`.

Proof. Bombieri–Lagarias's argument works for any multiset of points z_i with multiplicities m_i ≥ 1,
∑ m_i/|z_i|² < ∞, finitely many z_i in each disc and Re z_i bounded (`blSum_nonneg`,
`exists_blSum_neg` below; the latter is `LiCriterion.exists_liCoeff_neg` with the bound
Re(1/ρ) ≤ 1/|ρ|² replaced by |Re(1/z)| ≤ K/|z|²): the sums ∑ m_i Re(1 − (1 − 1/z_i)ⁿ) are all ≥ 0 when
every Re z_i = 1/2, and some are < 0 when some Re z_i < 1/2. Apply it to the rescaled zeros
z_ρ = (ρ + a − 1)/(2a − 1) = 1/2 + (ρ − 1/2)/(2a − 1), for which 1 − 1/z_ρ = (ρ − a)/(ρ + a − 1) and
Re z_ρ − 1/2 = (Re ρ − 1/2)/(2a − 1). A zero off the line, or its reflection 1 − ρ̄, gives
Re z_ρ < 1/2 whatever the sign of 2a − 1. ρ + a − 1 ≠ 0 because ζ has no real zeros in (0, 1)
(`RealZeros.riemannZeta_ne_zero_of_mem_Ioo`).
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.LiGeneral

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum LeanClassics.Li

/-! ### Bombieri–Lagarias for a general multiset -/

section BL

variable {ι : Type*} (m : ι → ℝ) (z : ι → ℂ)

/-- ∑ m_i Re(1 − (1 − 1/z_i)ⁿ). -/
def blSum (n : ℕ) : ℝ := ∑' i, m i * (1 - (1 - 1 / z i) ^ n).re

variable {m z}

lemma abs_re_inv_le {w : ℂ} {K : ℝ} (h : |w.re| ≤ K) : |(1 / w).re| ≤ K / Complex.normSq w := by
  rw [one_div, Complex.inv_re, abs_div, abs_of_nonneg (Complex.normSq_nonneg w)]
  exact div_le_div_of_nonneg_right h (Complex.normSq_nonneg w)

lemma norm_one_div_sq (w : ℂ) : ‖1 / w‖ ^ 2 = 1 / Complex.normSq w := by
  rw [norm_div, norm_one, div_pow, one_pow, ← Complex.normSq_eq_norm_sq]

lemma norm_one_sub_inv {w : ℂ} (h : w ≠ 0) : ‖1 - 1 / w‖ = ‖w - 1‖ / ‖w‖ := by
  rw [show (1 : ℂ) - 1 / w = (w - 1) / w by field_simp, norm_div]

lemma norm_one_sub_inv_eq_one {w : ℂ} (h0 : w ≠ 0) (h : w.re = 1 / 2) : ‖1 - 1 / w‖ = 1 := by
  rw [norm_one_sub_inv h0, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
  have : Complex.normSq (w - 1) = Complex.normSq w := by rw [normSq_sub_one, h]; ring
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma one_lt_norm_one_sub_inv {w : ℂ} (h0 : w ≠ 0) (h : w.re < 1 / 2) : 1 < ‖1 - 1 / w‖ := by
  rw [norm_one_sub_inv h0, one_lt_div (norm_pos_iff.2 h0)]
  have : Complex.normSq w < Complex.normSq (w - 1) := by rw [normSq_sub_one]; linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- The terms are absolutely summable. -/
theorem summable_bl {K : ℝ} (hm : ∀ i, 0 ≤ m i) (hK : ∀ i, |(z i).re| ≤ K)
    (hsum : Summable fun i => m i / Complex.normSq (z i))
    (hfin : ∀ R : ℝ, {i | ‖z i‖ < R}.Finite) (n : ℕ) :
    Summable fun i => m i * (1 - (1 - 1 / z i) ^ n).re := by
  refine (hsum.mul_left ((n : ℝ) * K + (n : ℝ) ^ 2 * 2 ^ n)).of_norm_bounded_eventually ?_
  filter_upwards [(hfin 1).compl_mem_cofinite] with i hi
  have h1 : 1 ≤ ‖z i‖ := not_lt.mp hi
  have hu : ‖1 / z i‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ h1 (by positivity)
  have hb := abs_re_one_sub_pow_le (1 / z i) n
  rw [norm_one_div_sq] at hb
  have hr := abs_re_inv_le (hK i)
  have hmi := hm i
  have hN : 0 ≤ 1 / Complex.normSq (z i) := by have := Complex.normSq_nonneg (z i); positivity
  have hpow : (1 + ‖1 / z i‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmi]
  have hK' : K / Complex.normSq (z i) = K * (1 / Complex.normSq (z i)) := by ring
  rw [hK'] at hr
  calc m i * |(1 - (1 - 1 / z i) ^ n).re|
      ≤ m i * (n * (K * (1 / Complex.normSq (z i)))
          + (n : ℝ) ^ 2 * (1 / Complex.normSq (z i)) * 2 ^ n) := by
        gcongr
        refine hb.trans ?_
        gcongr
    _ = ((n : ℝ) * K + (n : ℝ) ^ 2 * 2 ^ n) * (m i / Complex.normSq (z i)) := by ring

/-- If every point lies on Re z = 1/2, every sum is ≥ 0. -/
theorem blSum_nonneg (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, z i ≠ 0) (hre : ∀ i, (z i).re = 1 / 2)
    (n : ℕ) : 0 ≤ blSum m z n := by
  refine tsum_nonneg fun i => mul_nonneg (hm i) ?_
  have hw := norm_one_sub_inv_eq_one (hz i) (hre i)
  have h := re_le_norm' ((1 - 1 / z i) ^ n)
  rw [norm_pow, hw, one_pow] at h
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- If every point lies on Re z = 1/2 and some (1 − 1/z_i)ⁿ ≠ 1, the sum is > 0. -/
theorem blSum_pos {K : ℝ} (hm : ∀ i, 1 ≤ m i) (hz : ∀ i, z i ≠ 0) (hre : ∀ i, (z i).re = 1 / 2)
    (hK : ∀ i, |(z i).re| ≤ K) (hsum : Summable fun i => m i / Complex.normSq (z i))
    (hfin : ∀ R : ℝ, {i | ‖z i‖ < R}.Finite) {n : ℕ} {i₀ : ι} (hi₀ : (1 - 1 / z i₀) ^ n ≠ 1) :
    0 < blSum m z n := by
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hm i)
  have hterm : ∀ i, 0 ≤ (1 - (1 - 1 / z i) ^ n).re := by
    intro i
    have hw := norm_one_sub_inv_eq_one (hz i) (hre i)
    have h := re_le_norm' ((1 - 1 / z i) ^ n)
    rw [norm_pow, hw, one_pow] at h
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hpos : 0 < (1 - (1 - 1 / z i₀) ^ n).re := by
    have hw := norm_one_sub_inv_eq_one (hz i₀) (hre i₀)
    have hnorm : ‖(1 - 1 / z i₀) ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    have h := re_le_norm' ((1 - 1 / z i₀) ^ n)
    rw [hnorm] at h
    have hlt : ((1 - 1 / z i₀) ^ n).re < 1 :=
      lt_of_le_of_ne h fun e => hi₀ (eq_one_of_norm_eq_one_of_re_eq_one hnorm e)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact (summable_bl hm0 hK hsum hfin n).tsum_pos (fun i => mul_nonneg (hm0 i) (hterm i)) i₀
    (mul_pos (lt_of_lt_of_le one_pos (hm i₀)) hpos)

/-- **Bombieri–Lagarias, general multisets**: a point with Re z < 1/2 makes the sum negative for
arbitrarily large n. The proof is `LiCriterion.exists_liCoeff_neg` with Re(1/ρ) ≤ 1/|ρ|² replaced by
|Re(1/z)| ≤ K/|z|². -/
theorem exists_blSum_neg {K : ℝ} (hm : ∀ i, 1 ≤ m i) (hz : ∀ i, z i ≠ 0)
    (hK : ∀ i, |(z i).re| ≤ K) (hsum : Summable fun i => m i / Complex.normSq (z i))
    (hfin : ∀ R : ℝ, {i | ‖z i‖ < R}.Finite) {i₀ : ι} (h₀ : (z i₀).re < 1 / 2) (L : ℕ) :
    ∃ n ≥ L, blSum m z n < 0 := by
  classical
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hm i)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK i₀)
  set w : ι → ℂ := fun i => 1 - 1 / z i with hwdef
  have hw₀ : 1 < ‖w i₀‖ := one_lt_norm_one_sub_inv (hz i₀) h₀
  set δ : ℝ := (‖w i₀‖ - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the finitely many points with |1/z| ≥ δ
  set F : Finset ι := (hfin (1 / δ + 1)).toFinset with hF
  have hmemF : ∀ i, δ ≤ ‖1 / z i‖ → i ∈ F := by
    intro i hi
    rw [hF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hpos : 0 < ‖z i‖ := norm_pos_iff.2 (hz i)
    rw [norm_div, norm_one, le_div_iff₀ hpos] at hi
    have : ‖z i‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hu_w : ∀ i, ‖w i‖ - 1 ≤ ‖1 / z i‖ := by
    intro i
    have h := norm_sub_norm_le (w i) 1
    rw [norm_one] at h
    have e : w i - 1 = -(1 / z i) := by simp [w]
    rw [e, norm_neg] at h
    exact h
  have hi₀F : i₀ ∈ F := hmemF i₀ (by linarith [hu_w i₀])
  obtain ⟨im, himF, hmax⟩ := F.exists_max_image (fun i => ‖w i‖) ⟨i₀, hi₀F⟩
  set M : ℝ := ‖w im‖ with hM
  have hM₀ : ‖w i₀‖ ≤ M := hmax i₀ hi₀F
  have hM1 : 1 < M := lt_of_lt_of_le hw₀ hM₀
  have hMpos : 0 < M := by linarith
  set S : Finset ι := F.filter (fun i => ‖w i‖ = M) with hS
  have himS : im ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨himF, rfl⟩
  obtain ⟨r₂, hr₂0, hr₂M, hr₂lt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < M ∧ ∀ i ∈ F, ‖w i‖ < M → ‖w i‖ ≤ r := by
    rcases (F.filter (fun i => ‖w i‖ < M)).eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, hMpos, fun i hi hlt => ?_⟩
      have : i ∈ F.filter (fun i => ‖w i‖ < M) := Finset.mem_filter.2 ⟨hi, hlt⟩
      rw [h] at this; simp at this
    · obtain ⟨i', hi', hm'⟩ := Finset.exists_max_image _ (fun i => ‖w i‖) h
      exact ⟨‖w i'‖, norm_nonneg _, (Finset.mem_filter.1 hi').2,
        fun i hi hlt => hm' i (Finset.mem_filter.2 ⟨hi, hlt⟩)⟩
  have hr₂le : ∀ i ∈ F, i ∉ S → ‖w i‖ ≤ r₂ := by
    intro i hiF hiS
    have hlt : ‖w i‖ < M := by
      rcases (hmax i hiF).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hS, Finset.mem_filter]; exact ⟨hiF, h⟩) hiS
    exact hr₂lt i hiF hlt
  set ρ₁ : ℝ := 1 + δ with hρ₁
  have hρ₁M : ρ₁ < M := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  set A : ℝ := ∑' i, m i / Complex.normSq (z i) with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun i => div_nonneg (hm0 i) (Complex.normSq_nonneg _)
  set mF : ℝ := ∑ i ∈ F, m i with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun i _ => hm0 i
  -- eventually the S-terms win
  have hlim : Tendsto (fun d : ℕ => A * K * ((d : ℝ) ^ 1 * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
      + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) atTop (𝓝 0) := by
    have a1 : |1 / M| < 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_lt_one hMpos).2 hM1
    have a2 : |ρ₁ / M| < 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_lt_one hMpos).2 hρ₁M
    have a3 : |r₂ / M| < 1 := by
      rw [abs_of_nonneg (by positivity)]; exact (div_lt_one hMpos).2 hr₂M
    have t1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 a1
    have t2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 a2
    have t3 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one a1
    have t4 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one a3
    simpa using (((t1.const_mul (A * K)).add (t2.const_mul A)).add (t3.const_mul mF)).add
      (t4.const_mul mF)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  -- a common power where every S-term has Re((w/M)^d) ≥ 1/2
  obtain ⟨d, hdL, hd⟩ := exists_pow_re_ge (ι := S) (fun i => w i.1 / M)
    (fun i => by
      have := (Finset.mem_filter.1 i.2).2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos, this, div_self hMpos.ne'])
    (max L L₁)
  refine ⟨d, le_trans (le_max_left _ _) hdL, ?_⟩
  have hdL₁ := hL₁ d (le_trans (le_max_right _ _) hdL)
  -- pointwise bound
  set c : ℝ := (d : ℝ) * K + (d : ℝ) ^ 2 * ρ₁ ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  let g : ι → ℝ := fun i => c * (m i / Complex.normSq (z i))
      + ((if i ∈ F then m i * (1 + r₂ ^ d) else 0)
      - (if i ∈ S then m i * (M ^ d / 2 + r₂ ^ d) else 0))
  have hg : ∀ i, m i * (1 - (1 - 1 / z i) ^ d).re ≤ g i := by
    intro i
    have hmi := hm0 i
    have hfirst : 0 ≤ c * (m i / Complex.normSq (z i)) :=
      mul_nonneg hc0 (div_nonneg hmi (Complex.normSq_nonneg _))
    have hgen : (1 - (1 - 1 / z i) ^ d).re ≤ 1 + ‖w i‖ ^ d := by
      have := neg_norm_le_re ((1 - 1 / z i) ^ d)
      rw [norm_pow] at this
      simp only [Complex.sub_re, Complex.one_re]
      simp only [w] at this ⊢
      linarith
    by_cases hF' : i ∈ F
    · by_cases hS' : i ∈ S
      · have hre := hd ⟨i, hS'⟩
        simp only at hre
        have hwd : (w i ^ d).re = M ^ d * ((w i / M) ^ d).re := by
          rw [div_pow, ← Complex.ofReal_pow]
          rw [Complex.div_ofReal_re]
          field_simp
        have ht : (1 - (1 - 1 / z i) ^ d).re ≤ 1 - M ^ d / 2 := by
          simp only [Complex.sub_re, Complex.one_re]
          have : (1 / 2 : ℝ) * M ^ d ≤ M ^ d * ((w i / M) ^ d).re := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre (by positivity)
          simp only [w] at hwd
          linarith
        simp only [g, if_pos hF', if_pos hS']
        have : m i * (1 - (1 - 1 / z i) ^ d).re ≤ m i * (1 - M ^ d / 2) :=
          mul_le_mul_of_nonneg_left ht hmi
        nlinarith
      · have ht : (1 - (1 - 1 / z i) ^ d).re ≤ 1 + r₂ ^ d := by
          refine hgen.trans ?_
          gcongr
          exact hr₂le i hF' hS'
        simp only [g, if_pos hF', if_neg hS']
        have : m i * (1 - (1 - 1 / z i) ^ d).re ≤ m i * (1 + r₂ ^ d) :=
          mul_le_mul_of_nonneg_left ht hmi
        linarith
    · have hS' : i ∉ S := fun h => hF' (Finset.mem_filter.1 h).1
      have hu : ‖1 / z i‖ < δ := by
        by_contra hcon; exact hF' (hmemF i (not_lt.mp hcon))
      have hb := re_one_sub_pow_le (1 / z i) d
      rw [norm_one_div_sq] at hb
      have hN : 0 ≤ 1 / Complex.normSq (z i) := by have := Complex.normSq_nonneg (z i); positivity
      have hpow : (1 + ‖1 / z i‖) ^ d ≤ ρ₁ ^ d :=
        pow_le_pow_left₀ (by positivity) (by rw [hρ₁]; linarith) d
      have ht : (1 - (1 - 1 / z i) ^ d).re ≤ c * (1 / Complex.normSq (z i)) := by
        refine hb.trans ?_
        rw [hc]
        have hr := (le_abs_self _).trans (abs_re_inv_le (hK i))
        have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
        have h1 : (d : ℝ) * (1 / z i).re ≤ d * (K / Complex.normSq (z i)) :=
          mul_le_mul_of_nonneg_left hr hd0
        have hKe : K / Complex.normSq (z i) = K * (1 / Complex.normSq (z i)) := by ring
        rw [hKe] at h1
        have h2 : (d : ℝ) ^ 2 * (1 / Complex.normSq (z i)) * (1 + ‖1 / z i‖) ^ d
            ≤ (d : ℝ) ^ 2 * (1 / Complex.normSq (z i)) * ρ₁ ^ d :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        nlinarith
      simp only [g, if_neg hF', if_neg hS', sub_zero, add_zero]
      calc m i * (1 - (1 - 1 / z i) ^ d).re ≤ m i * (c * (1 / Complex.normSq (z i))) :=
            mul_le_mul_of_nonneg_left ht hmi
        _ = c * (m i / Complex.normSq (z i)) := by ring
  -- the sum of the bound
  have hgsum : HasSum g (c * A + (∑ i ∈ F, m i * (1 + r₂ ^ d)
      - ∑ i ∈ S, m i * (M ^ d / 2 + r₂ ^ d))) := by
    have hF' : HasSum (fun i => if i ∈ F then m i * (1 + r₂ ^ d) else 0)
        (∑ i ∈ F, m i * (1 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (s := F)
        (f := fun i => if i ∈ F then m i * (1 + r₂ ^ d) else 0) (fun i hi => by simp [hi])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    have hS' : HasSum (fun i => if i ∈ S then m i * (M ^ d / 2 + r₂ ^ d) else 0)
        (∑ i ∈ S, m i * (M ^ d / 2 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (s := S)
        (f := fun i => if i ∈ S then m i * (M ^ d / 2 + r₂ ^ d) else 0) (fun i hi => by simp [hi])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    exact (hsum.hasSum.mul_left c).add (hF'.sub hS')
  have hle := hasSum_le hg (summable_bl hm0 hK hsum hfin d).hasSum hgsum
  have hFsum : ∑ i ∈ F, m i * (1 + r₂ ^ d) = mF * (1 + r₂ ^ d) := by
    rw [hmF, Finset.sum_mul]
  have hSsum : M ^ d / 2 + r₂ ^ d ≤ ∑ i ∈ S, m i * (M ^ d / 2 + r₂ ^ d) := by
    have hpos : 0 ≤ M ^ d / 2 + r₂ ^ d := by positivity
    calc M ^ d / 2 + r₂ ^ d ≤ m im * (M ^ d / 2 + r₂ ^ d) :=
          le_mul_of_one_le_left hpos (hm im)
      _ ≤ _ := Finset.single_le_sum (f := fun i => m i * (M ^ d / 2 + r₂ ^ d))
          (fun i _ => mul_nonneg (hm0 i) hpos) himS
  -- multiply the eventual bound by M^d
  have hMd : 0 < M ^ d := by positivity
  have key : c * A + mF * (1 + r₂ ^ d) < M ^ d / 2 := by
    have e1 : (1 / M) ^ d * M ^ d = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hMpos.ne', one_pow]
    have e2 : (ρ₁ / M) ^ d * M ^ d = ρ₁ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have e3 : (r₂ / M) ^ d * M ^ d = r₂ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have := mul_lt_mul_of_pos_right hdL₁ hMd
    rw [hc]
    simp only [pow_one] at this
    have expand : (A * K * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = ((d : ℝ) * K + (d : ℝ) ^ 2 * ρ₁ ^ d) * A + mF * (1 + r₂ ^ d) := by
      rw [show (A * K * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = A * K * d * ((1 / M) ^ d * M ^ d) + A * d ^ 2 * ((ρ₁ / M) ^ d * M ^ d)
          + mF * ((1 / M) ^ d * M ^ d) + mF * ((r₂ / M) ^ d * M ^ d) by ring, e1, e2, e3]
      ring
    rw [expand] at this
    linarith
  have hr₂d : 0 ≤ r₂ ^ d := by positivity
  rw [blSum]
  linarith

end BL

/-! ### Sekatskii's generalized Li coefficients -/

/-- **Generalized Li coefficient** (Sekatskii 2014)
k_{n,a} = ∑_ρ m_ρ Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ) over the nontrivial zeros of ζ. -/
def liCoeffGen (a : ℝ) (n : ℕ) : ℝ :=
  ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)
    * (1 - ((ρ.1 - a) / (ρ.1 + a - 1)) ^ n).re

/-- a = 1 is Li's coefficient λ_n. -/
theorem liCoeffGen_one (n : ℕ) : liCoeffGen 1 n = liCoeff n := by
  rw [liCoeffGen, liCoeff]
  congr 1
  funext ρ
  have h := ne_zero ρ
  have e : (ρ.1 - ((1 : ℝ) : ℂ)) / (ρ.1 + ((1 : ℝ) : ℂ) - 1) = 1 - 1 / ρ.1 := by
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [e]

/-- The rescaled zero z_ρ = (ρ + a − 1)/(2a − 1). -/
def zs (a : ℝ) (ρ : StripZero) : ℂ := (ρ.1 + a - 1) / (2 * a - 1)

lemma two_a_sub_one_ne {a : ℝ} (ha : a ≠ 1 / 2) : (2 * (a : ℂ) - 1) ≠ 0 := by
  intro h
  apply ha
  have := congrArg Complex.re h
  simp at this
  linarith

lemma shift_ne_zero (a : ℝ) (ρ : StripZero) : ρ.1 + a - 1 ≠ 0 := by
  intro h
  have hρ : ρ.1 = ((1 - a : ℝ) : ℂ) := by push_cast; linear_combination h
  have hre : ρ.1.re = 1 - a := by rw [hρ]; simp
  have h0 := ρ.2.2.1
  have h1 := ρ.2.2.2
  rw [hre] at h0 h1
  exact RealZeros.riemannZeta_ne_zero_of_mem_Ioo h0 h1 (by rw [← hρ]; exact ρ.2.1)

lemma zs_ne_zero {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) : zs a ρ ≠ 0 :=
  div_ne_zero (shift_ne_zero a ρ) (two_a_sub_one_ne ha)

lemma one_sub_inv_zs {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) :
    1 - 1 / zs a ρ = (ρ.1 - a) / (ρ.1 + a - 1) := by
  have h1 := shift_ne_zero a ρ
  have h2 := two_a_sub_one_ne ha
  rw [zs]
  field_simp
  ring

lemma liCoeffGen_eq {a : ℝ} (ha : a ≠ 1 / 2) (n : ℕ) : liCoeffGen a n = blSum mult (zs a) n := by
  rw [liCoeffGen, blSum]
  congr 1
  funext ρ
  rw [one_sub_inv_zs ha]

lemma re_zs (a : ℝ) (ρ : StripZero) : (zs a ρ).re = (ρ.1.re + a - 1) / (2 * a - 1) := by
  rw [zs, show (2 * (a : ℂ) - 1) = ((2 * a - 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  simp

lemma re_zs_sub_half {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) :
    (zs a ρ).re - 1 / 2 = (ρ.1.re - 1 / 2) / (2 * a - 1) := by
  have hb : 2 * a - 1 ≠ 0 := fun h => ha (by linarith)
  rw [re_zs, eq_div_iff hb, sub_mul, div_mul_cancel₀ _ hb]
  ring

lemma abs_re_zs_le {a : ℝ} (ha : a ≠ 1 / 2) (ρ : StripZero) :
    |(zs a ρ).re| ≤ 1 / 2 + 1 / |2 * a - 1| := by
  have hb : 0 < |2 * a - 1| := abs_pos.2 fun h => ha (by linarith)
  have e : (zs a ρ).re = 1 / 2 + (ρ.1.re - 1 / 2) / (2 * a - 1) := by
    rw [← re_zs_sub_half ha]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div (ρ.1.re - 1 / 2)]
  have h1 : |ρ.1.re - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]
  have : |ρ.1.re - 1 / 2| / |2 * a - 1| ≤ 1 / |2 * a - 1| :=
    div_le_div_of_nonneg_right h1 hb.le
  have h2 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  rw [h2]
  linarith

lemma finite_norm_zs_lt {a : ℝ} (ha : a ≠ 1 / 2) (R : ℝ) : {ρ : StripZero | ‖zs a ρ‖ < R}.Finite := by
  refine (finite_norm_lt (R * ‖(2 * (a : ℂ) - 1)‖ + |a - 1| + 1)).subset ?_
  intro ρ hρ
  have hρ' : ‖zs a ρ‖ < R := hρ
  show ‖ρ.1‖ < R * ‖(2 * (a : ℂ) - 1)‖ + |a - 1| + 1
  have hn : 0 < ‖(2 * (a : ℂ) - 1)‖ := norm_pos_iff.2 (two_a_sub_one_ne ha)
  have hshift : ‖ρ.1 + a - 1‖ ≤ R * ‖(2 * (a : ℂ) - 1)‖ := by
    have : ‖zs a ρ‖ = ‖ρ.1 + a - 1‖ / ‖(2 * (a : ℂ) - 1)‖ := by rw [zs, norm_div]
    rw [this, div_lt_iff₀ hn] at hρ'
    exact hρ'.le
  have h1 : ‖ρ.1‖ ≤ ‖ρ.1 + a - 1‖ + |a - 1| := by
    have := norm_sub_le (ρ.1 + a - 1) ((a : ℂ) - 1)
    rw [show ρ.1 + a - 1 - ((a : ℂ) - 1) = ρ.1 by ring] at this
    have e : ‖((a : ℂ) - 1)‖ = |a - 1| := by
      rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    linarith
  linarith

lemma summable_mult_div_normSq_shift (c : ℂ) :
    Summable fun ρ : StripZero => mult ρ / Complex.normSq (ρ.1 + c) := by
  refine (summable_mult_div_normSq.mul_left 4).of_norm_bounded_eventually ?_
  filter_upwards [(finite_norm_lt (2 * ‖c‖ + 1)).compl_mem_cofinite] with ρ hρ
  have hbig : 2 * ‖c‖ + 1 ≤ ‖ρ.1‖ := not_lt.mp hρ
  have hlow : ‖ρ.1‖ / 2 ≤ ‖ρ.1 + c‖ := by
    have := norm_sub_norm_le ρ.1 (-c)
    rw [sub_neg_eq_add, norm_neg] at this
    have := norm_nonneg c
    linarith
  have hpos : 0 < ‖ρ.1‖ := by linarith [norm_nonneg c]
  have hsq : Complex.normSq ρ.1 / 4 ≤ Complex.normSq (ρ.1 + c) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have := pow_le_pow_left₀ (by positivity) hlow 2
    linarith [show (‖ρ.1‖ / 2) ^ 2 = ‖ρ.1‖ ^ 2 / 4 by ring]
  have hq : 0 < Complex.normSq ρ.1 := by
    rw [Complex.normSq_eq_norm_sq]; positivity
  have hm := mult_nonneg ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm (Complex.normSq_nonneg _))]
  calc mult ρ / Complex.normSq (ρ.1 + c) ≤ mult ρ / (Complex.normSq ρ.1 / 4) :=
        div_le_div_of_nonneg_left hm (by positivity) hsq
    _ = 4 * (mult ρ / Complex.normSq ρ.1) := by field_simp

lemma summable_mult_div_normSq_zs {a : ℝ} :
    Summable fun ρ : StripZero => mult ρ / Complex.normSq (zs a ρ) := by
  refine ((summable_mult_div_normSq_shift ((a : ℂ) - 1)).mul_left
    (Complex.normSq (2 * (a : ℂ) - 1))).congr fun ρ => ?_
  rw [zs, Complex.normSq_div, show ρ.1 + a - 1 = ρ.1 + ((a : ℂ) - 1) by ring]
  rcases eq_or_ne (Complex.normSq (ρ.1 + ((a : ℂ) - 1))) 0 with h | h
  · simp [h]
  · rw [div_div_eq_mul_div]; ring

/-- A zero off the critical line gives a rescaled zero with Re z_ρ < 1/2, whatever the sign of 2a − 1. -/
lemma exists_re_zs_lt {a : ℝ} (ha : a ≠ 1 / 2) (hRH : ¬RiemannHypothesis) :
    ∃ ρ : StripZero, (zs a ρ).re < 1 / 2 := by
  -- an off-line zero, and its reflection on the other side of the line
  have hboth : ∃ ρ : StripZero, ρ.1.re < 1 / 2 ∧ ∃ ρ' : StripZero, 1 / 2 < ρ'.1.re := by
    by_contra hcon
    apply hRH
    intro s hs htriv hs1
    have hstrip : 0 < s.re ∧ s.re < 1 := by
      rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
      · exact absurd h htriv
      · exact ⟨h.1, h.2.1⟩
    by_contra hne
    have hmem := zetaZeroConfig.reflect_mem s ⟨hs, hstrip⟩
    have hrefl : (reflect s).re = 1 - s.re := by
      show (1 - (starRingEnd ℂ) s).re = 1 - s.re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hcon ⟨⟨s, hs, hstrip⟩, h, ⟨reflect s, hmem⟩, by rw [hrefl]; linarith⟩
    · exact hcon ⟨⟨reflect s, hmem⟩, by rw [hrefl]; linarith, ⟨s, hs, hstrip⟩, h⟩
  obtain ⟨ρ, hρ, ρ', hρ'⟩ := hboth
  rcases lt_or_gt_of_ne (show 2 * a - 1 ≠ 0 from fun h => ha (by linarith)) with hb | hb
  · refine ⟨ρ', ?_⟩
    have e := re_zs_sub_half ha ρ'
    have : (ρ'.1.re - 1 / 2) / (2 * a - 1) < 0 := div_neg_of_pos_of_neg (by linarith) hb
    linarith
  · refine ⟨ρ, ?_⟩
    have e := re_zs_sub_half ha ρ
    have : (ρ.1.re - 1 / 2) / (2 * a - 1) < 0 := div_neg_of_neg_of_pos (by linarith) hb
    linarith

lemma re_zs_of_RH {a : ℝ} (ha : a ≠ 1 / 2) (hRH : RiemannHypothesis) (ρ : StripZero) :
    (zs a ρ).re = 1 / 2 := by
  have e := re_zs_sub_half ha ρ
  rw [re_of_RH hRH ρ, sub_self, zero_div] at e
  linarith

/-- The terms m_ρ Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ) are absolutely summable. -/
theorem summable_liGen {a : ℝ} (ha : a ≠ 1 / 2) (n : ℕ) :
    Summable fun ρ : StripZero => mult ρ * (1 - ((ρ.1 - a) / (ρ.1 + a - 1)) ^ n).re := by
  have h := summable_bl (fun ρ => mult_nonneg ρ) (abs_re_zs_le ha) summable_mult_div_normSq_zs
    (finite_norm_zs_lt ha) n
  simpa only [one_sub_inv_zs ha] using h

/-- Under RH, k_{n,a} ≥ 0. -/
theorem liCoeffGen_nonneg_of_RH {a : ℝ} (ha : a ≠ 1 / 2) (hRH : RiemannHypothesis) (n : ℕ) :
    0 ≤ liCoeffGen a n := by
  rw [liCoeffGen_eq ha]
  exact blSum_nonneg (fun ρ => mult_nonneg ρ) (zs_ne_zero ha) (re_zs_of_RH ha hRH) n

/-- A zero off the critical line makes k_{n,a} negative for arbitrarily large n. -/
theorem exists_liCoeffGen_neg {a : ℝ} (ha : a ≠ 1 / 2) (hRH : ¬RiemannHypothesis) (L : ℕ) :
    ∃ n ≥ L, liCoeffGen a n < 0 := by
  obtain ⟨ρ, hρ⟩ := exists_re_zs_lt ha hRH
  obtain ⟨n, hn, hneg⟩ := exists_blSum_neg one_le_mult (zs_ne_zero ha) (abs_re_zs_le ha)
    summable_mult_div_normSq_zs (finite_norm_zs_lt ha) hρ L
  exact ⟨n, hn, by rw [liCoeffGen_eq ha]; exact hneg⟩

/-- For n ≥ 1 some zero has ((ρ − a)/(ρ + a − 1))ⁿ ≠ 1: ρ ↦ 1 − 1/z_ρ is injective and there are only
n n-th roots of unity. -/
lemma exists_pow_ne_one_gen {a : ℝ} (ha : a ≠ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ρ : StripZero, (1 - 1 / zs a ρ) ^ n ≠ 1 := by
  by_contra h
  push Not at h
  have := infinite_stripZero
  let f : StripZero → (Polynomial.nthRoots n (1 : ℂ)).toFinset := fun ρ =>
    ⟨1 - 1 / zs a ρ, by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact h ρ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have e : 1 - 1 / zs a x = 1 - 1 / zs a y := congrArg Subtype.val hxy
    have e2 : zs a x = zs a y := by
      have : 1 / zs a x = 1 / zs a y := by linear_combination -e
      simpa using this
    have hb := two_a_sub_one_ne ha
    rw [zs, zs, div_left_inj' hb] at e2
    exact Subtype.ext (by linear_combination e2)
  have : Finite StripZero := Finite.of_injective f hf
  exact not_finite StripZero

/-- Under RH, k_{n,a} > 0 for every n ≥ 1. -/
theorem liCoeffGen_pos_of_RH {a : ℝ} (ha : a ≠ 1 / 2) (hRH : RiemannHypothesis) {n : ℕ}
    (hn : 1 ≤ n) : 0 < liCoeffGen a n := by
  obtain ⟨ρ, hρ⟩ := exists_pow_ne_one_gen ha hn
  rw [liCoeffGen_eq ha]
  exact blSum_pos one_le_mult (zs_ne_zero ha) (re_zs_of_RH ha hRH) (abs_re_zs_le ha)
    summable_mult_div_normSq_zs (finite_norm_zs_lt ha) hρ

/-- **Sekatskii's generalized Li criterion** (arXiv:1304.7895, Theorem 1): for every real
a ≠ 1/2, RH holds iff k_{n,a} = ∑_ρ m_ρ Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ) ≥ 0 for every n ≥ 1. -/
theorem riemannHypothesis_iff_liCoeffGen_nonneg {a : ℝ} (ha : a ≠ 1 / 2) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffGen a n := by
  refine ⟨fun hRH n _ => liCoeffGen_nonneg_of_RH ha hRH n, fun h => ?_⟩
  by_contra hRH
  obtain ⟨n, hn, hneg⟩ := exists_liCoeffGen_neg ha hRH 1
  exact absurd (h n hn) (not_le.2 hneg)

/-- **Sekatskii's generalized Li criterion**, strict form: for every real a ≠ 1/2, RH holds iff
k_{n,a} > 0 for every n ≥ 1. -/
theorem riemannHypothesis_iff_liCoeffGen_pos {a : ℝ} (ha : a ≠ 1 / 2) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffGen a n :=
  ⟨fun hRH _ hn => liCoeffGen_pos_of_RH ha hRH hn, fun h =>
    (riemannHypothesis_iff_liCoeffGen_nonneg ha).2 fun n hn => (h n hn).le⟩

/-- Off RH, k_{n,a} < 0 for infinitely many n. -/
theorem frequently_liCoeffGen_neg {a : ℝ} (ha : a ≠ 1 / 2) (hRH : ¬RiemannHypothesis) :
    ∃ᶠ n in atTop, liCoeffGen a n < 0 :=
  frequently_atTop.2 fun L => exists_liCoeffGen_neg ha hRH L

end LeanClassics.LiGeneral
