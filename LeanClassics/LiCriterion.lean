/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import LeanClassics.ZeroSumConstant
import LeanClassics.HadamardProduct
import LeanClassics.TrivialZeros
import LeanClassics.ZeroSums

/-
Li's criterion (X.-J. Li, J. Number Theory 65 (1997) 325–333), in the zero-sum form of Bombieri and
Lagarias (J. Number Theory 77 (1999) 274–287, Theorem 1 specialised to ζ). Volumes, issues and pages
checked against Crossref (DOIs 10.1006/jnth.1997.2137 and 10.1006/jnth.1999.2392) on 2026-10-22. The
wording of Bombieri–Lagarias's Theorem 1 (a statement for general multisets of complex numbers) was not
checked against the paper itself, which was not reachable; arXiv:1405.7354 (Lemma 1) cites it as
"[3, Theorem 1]".

  RH  ⇔  λ_n ≥ 0 for every n ≥ 1,    λ_n = ∑_ρ m_ρ Re(1 − (1 − 1/ρ)^n),

the sum running over the distinct nontrivial zeros ρ of ζ (0 < Re ρ < 1) with multiplicity
m_ρ = `(analyticOrderAt riemannZeta ρ).toNat`. Convention: λ_n is defined here as the sum of the REAL
parts, which converges absolutely (`summable_li`). Li's and Bombieri–Lagarias's λ_n is the sum of
1 − (1 − 1/ρ)^n with ρ and ρ̄ taken together; that sum is real and equals this one because the zeros
are closed under conjugation: `LiSymmetric.lean` (`tendsto_liSymSum`) proves the symmetric partial sums
over |Im ρ| ≤ T tend to λ_n, and `LiFormula.lean` (`liCoeff_eq_iteratedDeriv`) proves Li's formula
λ_n = (1/(n−1)!) dⁿ/dsⁿ [s^{n−1} log ξ(s)] at s = 1.

The strict form RH ⇔ λ_n > 0 for every n ≥ 1 is `riemannHypothesis_iff_liCoeff_pos` (under RH some zero
has (1 − 1/ρ)ⁿ ≠ 1, since there are infinitely many zeros and only n n-th roots of unity).

Also: λ_0 = 0 and λ_1 = 1 + γ/2 − ½ log 4π (`liCoeff_one`, from Davenport's constant).

Proof. Write w = 1 − 1/ρ and u = 1/ρ, so |w| = |ρ − 1|/|ρ| and |w| = 1 iff Re ρ = 1/2.
(⇒) Under RH every |w| = 1, so Re(1 − wⁿ) ≥ 1 − |wⁿ| = 0 termwise.
(⇐) If some zero has Re ρ ≠ 1/2, then it or its reflection 1 − ρ̄ has Re < 1/2, so |w| > 1. Only
finitely many zeros have |u| ≥ δ := (|w₀| − 1)/2; among them let M > 1 be the largest |w| and S the
zeros attaining it. For the others, (1 − u)ⁿ = 1 − nu + e with |e| ≤ n²|u|²(1 + |u|)ⁿ, so their terms
are at most (n + n²(1 + δ)ⁿ)/|ρ|²; the remaining finitely many are at most 1 + r₂ⁿ with r₂ < M. By
compactness of the torus, infinitely many n have Re((w/M)ⁿ) ≥ 1/2 for every ρ ∈ S, and for such n
the S-terms are at most 1 − Mⁿ/2, which beats the rest: λ_n < 0.
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.Li

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

/-- The summand Re(1 − (1 − 1/ρ)ⁿ). -/
def term (n : ℕ) (ρ : ℂ) : ℝ := (1 - (1 - 1 / ρ) ^ n).re

/-- **Keiper–Li coefficient** λ_n = ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ) over the nontrivial zeros of ζ. -/
def liCoeff (n : ℕ) : ℝ :=
  ∑' ρ : StripZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (1 - (1 - 1 / ρ.1) ^ n).re

/-- m_ρ as a real number. -/
abbrev mult (ρ : StripZero) : ℝ := ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)

lemma liCoeff_eq (n : ℕ) : liCoeff n = ∑' ρ : StripZero, mult ρ * term n ρ.1 := rfl

lemma one_le_mult (ρ : StripZero) : 1 ≤ mult ρ := by
  have := zetaZeroConfig.one_le_mult ρ.1 ρ.2
  exact_mod_cast this

lemma mult_nonneg (ρ : StripZero) : 0 ≤ mult ρ := zero_le_one.trans (one_le_mult ρ)

lemma ne_zero (ρ : StripZero) : ρ.1 ≠ 0 := by
  intro h; have := ρ.2.2.1; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this

lemma summable_mult_div_normSq :
    Summable (fun ρ : StripZero => mult ρ / Complex.normSq ρ.1) :=
  summable_mult_div_normSq_carrier

lemma finite_norm_lt (R : ℝ) : {ρ : StripZero | ‖ρ.1‖ < R}.Finite := by
  have hw := zetaZeroConfig.finite_window (-R) R
  refine (hw.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  have hρ' : ‖ρ.1‖ < R := hρ
  have him := Complex.abs_im_le_norm ρ.1
  refine ⟨ρ.2, ?_, ?_⟩ <;> [linarith [neg_abs_le ρ.1.im]; linarith [le_abs_self ρ.1.im]]

/-! ### The binomial remainder -/

lemma norm_pow_remainder_le (u : ℂ) (n : ℕ) :
    ‖(1 - u) ^ n - 1 + n * u‖ ≤ (n : ℝ) ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 - u) ^ (n + 1) - 1 + ((n + 1 : ℕ) : ℂ) * u
        = (1 - u) * ((1 - u) ^ n - 1 + n * u) + n * u ^ 2 := by push_cast; ring
    rw [e]
    have h1 : ‖1 - u‖ ≤ 1 + ‖u‖ := (norm_sub_le _ _).trans (by simp)
    have hu := norm_nonneg u
    have hp : 1 ≤ (1 + ‖u‖) ^ n := one_le_pow₀ (by linarith)
    have hE := norm_nonneg ((1 - u) ^ n - 1 + n * u)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hq : 1 ≤ (1 + ‖u‖) ^ n * (1 + ‖u‖) := by nlinarith
    have hnu : 0 ≤ (n : ℝ) * ‖u‖ ^ 2 := by positivity
    have a1 : ‖1 - u‖ * ‖(1 - u) ^ n - 1 + n * u‖ ≤ (1 + ‖u‖) * ((n : ℝ) ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖) ^ n) :=
      mul_le_mul h1 ih hE (by positivity)
    have a2 : (n : ℝ) * ‖u‖ ^ 2 ≤ n * ‖u‖ ^ 2 * ((1 + ‖u‖) ^ n * (1 + ‖u‖)) :=
      le_mul_of_one_le_right hnu hq
    have hX : 0 ≤ ‖u‖ ^ 2 * ((1 + ‖u‖) ^ n * (1 + ‖u‖)) := by positivity
    have a3 := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hX
    calc ‖(1 - u) * ((1 - u) ^ n - 1 + n * u) + n * u ^ 2‖
        ≤ ‖1 - u‖ * ‖(1 - u) ^ n - 1 + n * u‖ + n * ‖u‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖) ^ (n + 1) := by
          rw [pow_succ (1 + ‖u‖) n]; push_cast
          nlinarith [a1, a2, a3]

lemma neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.1 (Complex.abs_re_le_norm z)).1

lemma re_le_norm' (z : ℂ) : z.re ≤ ‖z‖ := (abs_le.1 (Complex.abs_re_le_norm z)).2

/-- Re(1 − (1 − u)ⁿ) ≤ n·Re u + n²|u|²(1 + |u|)ⁿ. -/
lemma re_one_sub_pow_le (u : ℂ) (n : ℕ) :
    (1 - (1 - u) ^ n).re ≤ n * u.re + (n : ℝ) ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖) ^ n := by
  have e : 1 - (1 - u) ^ n = n * u - ((1 - u) ^ n - 1 + n * u) := by ring
  rw [e, Complex.sub_re]
  have h1 : ((n : ℂ) * u).re = n * u.re := by simp
  rw [h1]
  have h2 := neg_norm_le_re ((1 - u) ^ n - 1 + n * u)
  have h3 := norm_pow_remainder_le u n
  linarith

lemma abs_re_one_sub_pow_le (u : ℂ) (n : ℕ) :
    |(1 - (1 - u) ^ n).re| ≤ n * |u.re| + (n : ℝ) ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖) ^ n := by
  have e : 1 - (1 - u) ^ n = n * u - ((1 - u) ^ n - 1 + n * u) := by ring
  rw [e, Complex.sub_re]
  have h1 : ((n : ℂ) * u).re = n * u.re := by simp
  rw [h1]
  have h2 := Complex.abs_re_le_norm ((1 - u) ^ n - 1 + n * u)
  have h3 := norm_pow_remainder_le u n
  calc |n * u.re - ((1 - u) ^ n - 1 + n * u).re|
      ≤ |n * u.re| + |((1 - u) ^ n - 1 + n * u).re| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n)]; linarith

/-! ### Facts about 1/ρ and 1 − 1/ρ for a nontrivial zero -/

lemma re_inv_nonneg (ρ : StripZero) : 0 ≤ (1 / ρ.1).re := by
  rw [one_div, Complex.inv_re]; exact div_nonneg ρ.2.2.1.le (Complex.normSq_nonneg _)

lemma re_inv_le (ρ : StripZero) : (1 / ρ.1).re ≤ 1 / Complex.normSq ρ.1 := by
  rw [one_div, Complex.inv_re, one_div]
  have := Complex.normSq_nonneg ρ.1
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 this) ρ.2.2.2.le

lemma norm_inv_sq (ρ : StripZero) : ‖1 / ρ.1‖ ^ 2 = 1 / Complex.normSq ρ.1 := by
  rw [norm_div, norm_one, div_pow, one_pow, ← Complex.normSq_eq_norm_sq]

lemma normSq_sub_one (ρ : ℂ) : Complex.normSq (ρ - 1) = Complex.normSq ρ + 1 - 2 * ρ.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]; ring

lemma norm_w (ρ : StripZero) : ‖1 - 1 / ρ.1‖ = ‖ρ.1 - 1‖ / ‖ρ.1‖ := by
  have h := ne_zero ρ
  rw [show (1 : ℂ) - 1 / ρ.1 = (ρ.1 - 1) / ρ.1 by field_simp, norm_div]

lemma norm_w_eq_one {ρ : StripZero} (h : ρ.1.re = 1 / 2) : ‖1 - 1 / ρ.1‖ = 1 := by
  rw [norm_w, div_eq_one_iff_eq (norm_ne_zero_iff.2 (ne_zero ρ))]
  have : Complex.normSq (ρ.1 - 1) = Complex.normSq ρ.1 := by rw [normSq_sub_one, h]; ring
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma one_lt_norm_w {ρ : StripZero} (h : ρ.1.re < 1 / 2) : 1 < ‖1 - 1 / ρ.1‖ := by
  rw [norm_w, one_lt_div (norm_pos_iff.2 (ne_zero ρ))]
  have : Complex.normSq ρ.1 < Complex.normSq (ρ.1 - 1) := by rw [normSq_sub_one]; linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-! ### Convergence -/

/-- The terms m_ρ Re(1 − (1 − 1/ρ)ⁿ) are absolutely summable. -/
theorem summable_li (n : ℕ) : Summable (fun ρ : StripZero => mult ρ * term n ρ.1) := by
  refine (summable_mult_div_normSq.mul_left ((n : ℝ) + (n : ℝ) ^ 2 * 2 ^ n)).of_norm_bounded_eventually
    ?_
  filter_upwards [(finite_norm_lt 1).compl_mem_cofinite] with ρ hρ
  have h1 : 1 ≤ ‖ρ.1‖ := not_lt.mp hρ
  have hu : ‖1 / ρ.1‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ h1 (by positivity)
  have hb := abs_re_one_sub_pow_le (1 / ρ.1) n
  rw [abs_of_nonneg (re_inv_nonneg ρ), norm_inv_sq] at hb
  have hm := mult_nonneg ρ
  have hN : 0 ≤ 1 / Complex.normSq ρ.1 := by have := Complex.normSq_nonneg ρ.1; positivity
  have hpow : (1 + ‖1 / ρ.1‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm, term]
  calc mult ρ * |(1 - (1 - 1 / ρ.1) ^ n).re|
      ≤ mult ρ * (n * (1 / Complex.normSq ρ.1) + (n : ℝ) ^ 2 * (1 / Complex.normSq ρ.1) * 2 ^ n) := by
        gcongr
        refine hb.trans ?_
        gcongr
        exact re_inv_le ρ
    _ = ((n : ℝ) + (n : ℝ) ^ 2 * 2 ^ n) * (mult ρ / Complex.normSq ρ.1) := by ring

lemma hasSum_li (n : ℕ) : HasSum (fun ρ : StripZero => mult ρ * term n ρ.1) (liCoeff n) :=
  (summable_li n).hasSum

/-! ### Values -/

@[simp] theorem liCoeff_zero : liCoeff 0 = 0 := by simp [liCoeff]

/-- λ_1 = ∑_ρ m_ρ Re(1/ρ) = 1 + γ/2 − ½ log 4π. -/
theorem liCoeff_one :
    liCoeff 1 = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  rw [liCoeff]
  convert hasSum_re_inv_zeros.tsum_eq using 3 with ρ
  simp

/-! ### RH ⇒ λ_n ≥ 0 -/

lemma re_of_RH (hRH : RiemannHypothesis) (ρ : StripZero) : ρ.1.re = 1 / 2 := by
  refine hRH ρ.1 ρ.2.1 ?_ ?_
  · rintro ⟨k, hk⟩
    have h0 := ρ.2.2.1
    rw [hk] at h0
    simp at h0
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  · intro h; have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this

theorem liCoeff_nonneg_of_RH (hRH : RiemannHypothesis) (n : ℕ) : 0 ≤ liCoeff n := by
  rw [liCoeff_eq]
  refine tsum_nonneg fun ρ => mul_nonneg (mult_nonneg ρ) ?_
  have hw := norm_w_eq_one (re_of_RH hRH ρ)
  have h := re_le_norm' ((1 - 1 / ρ.1) ^ n)
  rw [norm_pow, hw, one_pow] at h
  simp only [term, Complex.sub_re, Complex.one_re]
  linarith

/-- There are infinitely many nontrivial zeros (from ∑ m_ρ/γ = ∞, `RvM.not_summable_mult_div_im`). -/
lemma infinite_stripZero : Infinite StripZero := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have : Finite RvM.UpperZero :=
    Finite.of_injective (fun ρ : RvM.UpperZero => (⟨ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2.1⟩ : StripZero))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  exact RvM.not_summable_mult_div_im (Summable.of_finite)

/-- For n ≥ 1 some nontrivial zero has (1 − 1/ρ)ⁿ ≠ 1: the map ρ ↦ 1 − 1/ρ is injective and there are
only n n-th roots of unity. -/
lemma exists_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : ∃ ρ : StripZero, (1 - 1 / ρ.1) ^ n ≠ 1 := by
  by_contra h
  push Not at h
  have := infinite_stripZero
  let f : StripZero → (Polynomial.nthRoots n (1 : ℂ)).toFinset := fun ρ =>
    ⟨1 - 1 / ρ.1, by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact h ρ⟩
  have hf : Function.Injective f := by
    intro a b hab
    have e : 1 - 1 / a.1 = 1 - 1 / b.1 := congrArg Subtype.val hab
    have : 1 / a.1 = 1 / b.1 := by linear_combination -e
    exact Subtype.ext (by simpa using this)
  have : Finite StripZero := Finite.of_injective f hf
  exact not_finite StripZero

lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (h1 : ‖z‖ = 1) (h2 : z.re = 1) : z = 1 := by
  have hs := Complex.normSq_eq_norm_sq z
  rw [h1, Complex.normSq_apply, h2] at hs
  have him : z.im = 0 := by nlinarith
  exact Complex.ext (by simpa using h2) (by simpa using him)

/-- Under RH, λ_n > 0 for every n ≥ 1 (the strict form). -/
theorem liCoeff_pos_of_RH (hRH : RiemannHypothesis) {n : ℕ} (hn : 1 ≤ n) : 0 < liCoeff n := by
  have hterm : ∀ ρ : StripZero, 0 ≤ term n ρ.1 := by
    intro ρ
    have hw := norm_w_eq_one (re_of_RH hRH ρ)
    have h := re_le_norm' ((1 - 1 / ρ.1) ^ n)
    rw [norm_pow, hw, one_pow] at h
    simp only [term, Complex.sub_re, Complex.one_re]
    linarith
  obtain ⟨ρ, hρ⟩ := exists_pow_ne_one hn
  have hpos : 0 < term n ρ.1 := by
    have hw := norm_w_eq_one (re_of_RH hRH ρ)
    have hnorm : ‖(1 - 1 / ρ.1) ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    have h := re_le_norm' ((1 - 1 / ρ.1) ^ n)
    rw [hnorm] at h
    have hlt : ((1 - 1 / ρ.1) ^ n).re < 1 :=
      lt_of_le_of_ne h fun e => hρ (eq_one_of_norm_eq_one_of_re_eq_one hnorm e)
    simp only [term, Complex.sub_re, Complex.one_re]
    linarith
  rw [liCoeff_eq]
  exact (summable_li n).tsum_pos (fun ρ => mul_nonneg (mult_nonneg ρ) (hterm ρ)) ρ
    (mul_pos (lt_of_lt_of_le one_pos (one_le_mult ρ)) hpos)

/-! ### λ_n ≥ 0 for all n ⇒ RH -/

/-- For finitely many points on the unit circle, some common power ≥ L has all real parts ≥ 1/2. -/
lemma exists_pow_re_ge {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (L : ℕ) :
    ∃ d ≥ L, ∀ i, 1 / 2 ≤ (z i ^ d).re := by
  let v : ℕ → (ι → ℂ) := fun j i => z i ^ ((L + 1) * j)
  have hv : ∀ j, v j ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro j
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp [v, norm_pow, hz]
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq hv
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (1 / 2) (by norm_num)
  have h := hN (N + 1) (by omega)
  have hlt : φ N < φ (N + 1) := hφ (by omega)
  refine ⟨(L + 1) * (φ (N + 1) - φ N), ?_, fun i => ?_⟩
  · have : 1 ≤ φ (N + 1) - φ N := by omega
    nlinarith
  · have hi : ‖z i ^ ((L + 1) * φ (N + 1)) - z i ^ ((L + 1) * φ N)‖ < 1 / 2 := by
      have := (dist_le_pi_dist (v (φ (N + 1))) (v (φ N)) i).trans_lt h
      simpa [v, dist_eq_norm] using this
    have hsplit : (L + 1) * φ (N + 1) = (L + 1) * φ N + (L + 1) * (φ (N + 1) - φ N) := by
      rw [← mul_add]; congr 1; omega
    rw [hsplit, pow_add] at hi
    have e : z i ^ ((L + 1) * φ N) * z i ^ ((L + 1) * (φ (N + 1) - φ N)) - z i ^ ((L + 1) * φ N)
        = z i ^ ((L + 1) * φ N) * (z i ^ ((L + 1) * (φ (N + 1) - φ N)) - 1) := by ring
    rw [e, norm_mul, norm_pow, hz, one_pow, one_mul] at hi
    have hr := Complex.abs_re_le_norm (z i ^ ((L + 1) * (φ (N + 1) - φ N)) - 1)
    rw [Complex.sub_re, Complex.one_re] at hr
    linarith [(abs_le.1 hr).1]

/-- A zero with Re ρ < 1/2 makes λ_n negative for arbitrarily large n. -/
theorem exists_liCoeff_neg {ρ₀ : StripZero} (h₀ : ρ₀.1.re < 1 / 2) (L : ℕ) :
    ∃ n ≥ L, liCoeff n < 0 := by
  set w : StripZero → ℂ := fun ρ => 1 - 1 / ρ.1 with hwdef
  have hw₀ : 1 < ‖w ρ₀‖ := one_lt_norm_w h₀
  set δ : ℝ := (‖w ρ₀‖ - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the finitely many zeros with |1/ρ| ≥ δ
  set F : Finset StripZero := (finite_norm_lt (1 / δ + 1)).toFinset with hF
  have hmemF : ∀ ρ : StripZero, δ ≤ ‖1 / ρ.1‖ → ρ ∈ F := by
    intro ρ hρ
    rw [hF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hpos : 0 < ‖ρ.1‖ := norm_pos_iff.2 (ne_zero ρ)
    rw [norm_div, norm_one, le_div_iff₀ hpos] at hρ
    have : ‖ρ.1‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hu_w : ∀ ρ : StripZero, ‖w ρ‖ - 1 ≤ ‖1 / ρ.1‖ := by
    intro ρ
    have h := norm_sub_norm_le (w ρ) 1
    rw [norm_one] at h
    have e : w ρ - 1 = -(1 / ρ.1) := by simp [w]
    rw [e, norm_neg] at h
    exact h
  have hρ₀F : ρ₀ ∈ F := hmemF ρ₀ (by linarith [hu_w ρ₀])
  obtain ⟨ρm, hρmF, hmax⟩ := F.exists_max_image (fun ρ => ‖w ρ‖) ⟨ρ₀, hρ₀F⟩
  set M : ℝ := ‖w ρm‖ with hM
  have hM₀ : ‖w ρ₀‖ ≤ M := hmax ρ₀ hρ₀F
  have hM1 : 1 < M := lt_of_lt_of_le hw₀ hM₀
  have hMpos : 0 < M := by linarith
  set S : Finset StripZero := F.filter (fun ρ => ‖w ρ‖ = M) with hS
  have hρmS : ρm ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨hρmF, rfl⟩
  obtain ⟨r₂, hr₂0, hr₂M, hr₂lt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < M ∧ ∀ ρ ∈ F, ‖w ρ‖ < M → ‖w ρ‖ ≤ r := by
    rcases (F.filter (fun ρ => ‖w ρ‖ < M)).eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, hMpos, fun ρ hρ hlt => ?_⟩
      have : ρ ∈ F.filter (fun ρ => ‖w ρ‖ < M) := Finset.mem_filter.2 ⟨hρ, hlt⟩
      rw [h] at this; simp at this
    · obtain ⟨ρ', hρ', hm'⟩ := Finset.exists_max_image _ (fun ρ => ‖w ρ‖) h
      exact ⟨‖w ρ'‖, norm_nonneg _, (Finset.mem_filter.1 hρ').2,
        fun ρ hρ hlt => hm' ρ (Finset.mem_filter.2 ⟨hρ, hlt⟩)⟩
  have hr₂le : ∀ ρ ∈ F, ρ ∉ S → ‖w ρ‖ ≤ r₂ := by
    intro ρ hρF hρS
    have hlt : ‖w ρ‖ < M := by
      rcases (hmax ρ hρF).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hS, Finset.mem_filter]; exact ⟨hρF, h⟩) hρS
    exact hr₂lt ρ hρF hlt
  set ρ₁ : ℝ := 1 + δ with hρ₁
  have hρ₁M : ρ₁ < M := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  set A : ℝ := ∑' ρ : StripZero, mult ρ / Complex.normSq ρ.1 with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun ρ => div_nonneg (mult_nonneg ρ) (Complex.normSq_nonneg _)
  set mF : ℝ := ∑ ρ ∈ F, mult ρ with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun ρ _ => mult_nonneg ρ
  -- eventually the S-terms win
  have hlim : Tendsto (fun d : ℕ => A * ((d : ℝ) ^ 1 * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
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
    simpa using (((t1.const_mul A).add (t2.const_mul A)).add (t3.const_mul mF)).add
      (t4.const_mul mF)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  -- a common power where every S-term has Re((w/M)^d) ≥ 1/2
  obtain ⟨d, hdL, hd⟩ := exists_pow_re_ge (ι := S) (fun ρ => w ρ.1 / M)
    (fun ρ => by
      have := (Finset.mem_filter.1 ρ.2).2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos, this, div_self hMpos.ne'])
    (max L L₁)
  refine ⟨d, le_trans (le_max_left _ _) hdL, ?_⟩
  have hdL₁ := hL₁ d (le_trans (le_max_right _ _) hdL)
  -- pointwise bound
  set c : ℝ := (d : ℝ) + (d : ℝ) ^ 2 * ρ₁ ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  let g : StripZero → ℝ := fun ρ => c * (mult ρ / Complex.normSq ρ.1)
      + ((if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0)
      - (if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0))
  have hg : ∀ ρ, mult ρ * term d ρ.1 ≤ g ρ := by
    intro ρ
    have hm := mult_nonneg ρ
    have hfirst : 0 ≤ c * (mult ρ / Complex.normSq ρ.1) :=
      mul_nonneg hc0 (div_nonneg hm (Complex.normSq_nonneg _))
    have hgen : term d ρ.1 ≤ 1 + ‖w ρ‖ ^ d := by
      have := neg_norm_le_re ((1 - 1 / ρ.1) ^ d)
      rw [norm_pow] at this
      simp only [term, Complex.sub_re, Complex.one_re]
      simp only [w] at this ⊢
      linarith
    by_cases hF' : ρ ∈ F
    · by_cases hS' : ρ ∈ S
      · have hre := hd ⟨ρ, hS'⟩
        simp only at hre
        have hwd : (w ρ ^ d).re = M ^ d * ((w ρ / M) ^ d).re := by
          rw [div_pow, ← Complex.ofReal_pow]
          rw [Complex.div_ofReal_re]
          field_simp
        have ht : term d ρ.1 ≤ 1 - M ^ d / 2 := by
          simp only [term, Complex.sub_re, Complex.one_re]
          have : (1 / 2 : ℝ) * M ^ d ≤ M ^ d * ((w ρ / M) ^ d).re := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre (by positivity)
          simp only [w] at hwd
          linarith
        simp only [g, if_pos hF', if_pos hS']
        have : mult ρ * term d ρ.1 ≤ mult ρ * (1 - M ^ d / 2) := mul_le_mul_of_nonneg_left ht hm
        nlinarith
      · have ht : term d ρ.1 ≤ 1 + r₂ ^ d := by
          refine hgen.trans ?_
          gcongr
          exact hr₂le ρ hF' hS'
        simp only [g, if_pos hF', if_neg hS']
        have : mult ρ * term d ρ.1 ≤ mult ρ * (1 + r₂ ^ d) := mul_le_mul_of_nonneg_left ht hm
        linarith
    · have hS' : ρ ∉ S := fun h => hF' (Finset.mem_filter.1 h).1
      have hu : ‖1 / ρ.1‖ < δ := by
        by_contra hcon; exact hF' (hmemF ρ (not_lt.mp hcon))
      have hb := re_one_sub_pow_le (1 / ρ.1) d
      rw [norm_inv_sq] at hb
      have hN : 0 ≤ 1 / Complex.normSq ρ.1 := by have := Complex.normSq_nonneg ρ.1; positivity
      have hpow : (1 + ‖1 / ρ.1‖) ^ d ≤ ρ₁ ^ d :=
        pow_le_pow_left₀ (by positivity) (by rw [hρ₁]; linarith) d
      have ht : term d ρ.1 ≤ c * (1 / Complex.normSq ρ.1) := by
        refine hb.trans ?_
        rw [hc]
        have := re_inv_le ρ
        have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
        have h1 : (d : ℝ) * (1 / ρ.1).re ≤ d * (1 / Complex.normSq ρ.1) :=
          mul_le_mul_of_nonneg_left this hd0
        have h2 : (d : ℝ) ^ 2 * (1 / Complex.normSq ρ.1) * (1 + ‖1 / ρ.1‖) ^ d
            ≤ (d : ℝ) ^ 2 * (1 / Complex.normSq ρ.1) * ρ₁ ^ d :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        nlinarith
      simp only [g, if_neg hF', if_neg hS', sub_zero, add_zero]
      calc mult ρ * term d ρ.1 ≤ mult ρ * (c * (1 / Complex.normSq ρ.1)) :=
            mul_le_mul_of_nonneg_left ht hm
        _ = c * (mult ρ / Complex.normSq ρ.1) := by ring
  -- the sum of the bound
  have hgsum : HasSum g (c * A + (∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d)
      - ∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d))) := by
    have hF' : HasSum (fun ρ : StripZero => if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0)
        (∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional StripZero) (s := F)
        (f := fun ρ => if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0) (fun ρ hρ => by simp [hρ])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    have hS' : HasSum (fun ρ : StripZero => if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0)
        (∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional StripZero) (s := S)
        (f := fun ρ => if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0) (fun ρ hρ => by simp [hρ])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    exact (summable_mult_div_normSq.hasSum.mul_left c).add (hF'.sub hS')
  have hle := hasSum_le hg (hasSum_li d) hgsum
  have hFsum : ∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d) = mF * (1 + r₂ ^ d) := by
    rw [hmF, Finset.sum_mul]
  have hSsum : M ^ d / 2 + r₂ ^ d ≤ ∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d) := by
    have hpos : 0 ≤ M ^ d / 2 + r₂ ^ d := by positivity
    calc M ^ d / 2 + r₂ ^ d ≤ mult ρm * (M ^ d / 2 + r₂ ^ d) :=
          le_mul_of_one_le_left hpos (one_le_mult ρm)
      _ ≤ _ := Finset.single_le_sum (f := fun ρ => mult ρ * (M ^ d / 2 + r₂ ^ d))
          (fun ρ _ => mul_nonneg (mult_nonneg ρ) hpos) hρmS
  -- multiply the eventual bound by M^d
  have hMd : 0 < M ^ d := by positivity
  have key : c * A + mF * (1 + r₂ ^ d) < M ^ d / 2 := by
    have e1 : (1 / M) ^ d * M ^ d = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hMpos.ne', one_pow]
    have e2 : (ρ₁ / M) ^ d * M ^ d = ρ₁ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have e3 : (r₂ / M) ^ d * M ^ d = r₂ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have := mul_lt_mul_of_pos_right hdL₁ hMd
    rw [hc]
    simp only [pow_one] at this
    have expand : (A * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = ((d : ℝ) + (d : ℝ) ^ 2 * ρ₁ ^ d) * A + mF * (1 + r₂ ^ d) := by
      rw [show (A * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = A * d * ((1 / M) ^ d * M ^ d) + A * d ^ 2 * ((ρ₁ / M) ^ d * M ^ d)
          + mF * ((1 / M) ^ d * M ^ d) + mF * ((r₂ / M) ^ d * M ^ d) by ring, e1, e2, e3]
      ring
    rw [expand] at this
    linarith
  have hr₂d : 0 ≤ r₂ ^ d := by positivity
  linarith

/-- **Li's criterion** (Li 1997; Bombieri–Lagarias 1999): RH holds iff every Keiper–Li coefficient
λ_n = ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ), n ≥ 1, is nonnegative. -/
theorem riemannHypothesis_iff_liCoeff_nonneg :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff n := by
  refine ⟨fun hRH n _ => liCoeff_nonneg_of_RH hRH n, fun hli => ?_⟩
  intro s hs htriv hs1
  have hstrip : 0 < s.re ∧ s.re < 1 := by
    rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
    · exact absurd h htriv
    · exact ⟨h.1, h.2.1⟩
  by_contra hne
  have hneg : ∃ ρ : StripZero, ρ.1.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨s, hs, hstrip⟩, h⟩
    · have hmem := zetaZeroConfig.reflect_mem s ⟨hs, hstrip⟩
      refine ⟨⟨reflect s, hmem⟩, ?_⟩
      show (1 - (starRingEnd ℂ) s).re < 1 / 2
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  obtain ⟨ρ, hρ⟩ := hneg
  obtain ⟨n, hn, hneg⟩ := exists_liCoeff_neg hρ 1
  exact absurd (hli n hn) (not_le.2 hneg)

/-- **Li's criterion**, strict form (as stated in Li 1997): RH holds iff λ_n > 0 for every n ≥ 1. -/
theorem riemannHypothesis_iff_liCoeff_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff n :=
  ⟨fun hRH _ hn => liCoeff_pos_of_RH hRH hn, fun h =>
    riemannHypothesis_iff_liCoeff_nonneg.2 fun n hn => (h n hn).le⟩

end LeanClassics.Li
