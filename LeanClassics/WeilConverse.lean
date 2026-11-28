/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeilConverse.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import LeanClassics.WeilPositivity
import LeanClassics.WeilLaplace

/-!
# Weil's positivity criterion: positivity ⇒ RH, and the iff

`riemannHypothesis_of_weil_nonneg`: if `Re W(f ⋆ f̃) ≥ 0` for every smooth compactly supported `f`, then RH.

Route. Fix a smooth bump `φ`. Positivity of `W(τ_t φ + c φ)` for all `c ∈ ℂ` (Weil's form is Hermitian and
translation invariant) bounds `Φ(t) := W(τ_t φ, φ) = Σ_ρ m_ρ h_φ(γ_ρ) conj(h_φ(conj γ_ρ)) e^{(ρ−1/2)t}` by `W(φ, φ)`.
`exp_sum_coeff_eq_zero` (Laplace transform) then kills the coefficient of every `ρ` with `Re ρ > 1/2`, and `φ` is
scaled so that the coefficient of a given zero is nonzero.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate ComplexOrder ContDiff

namespace LeanClassics.Weil

open Zeta23 Zeta23.EF

/-! ### Linear algebra of `paperFT` -/

lemma integrable_mul_cexp {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (z : ℂ) :
    Integrable (fun u : ℝ => f u * cexp (I * z * u)) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport (hfc.mul_right)

lemma paperFT_add_smul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (c z : ℂ) :
    paperFT (fun u => f u + c * g u) z = paperFT f z + c * paperFT g z := by
  unfold paperFT
  rw [← integral_const_mul, ← integral_add (integrable_mul_cexp hf hfc z)
    ((integrable_mul_cexp hg hgc z).const_mul c)]
  congr 1; ext u; ring

/-- Translation `τ_t f (u) = f(u − t)`. -/
def tr (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun u => f (u - t)

lemma paperFT_tr (t : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    paperFT (tr t f) z = cexp (I * z * t) * paperFT f z := by
  unfold paperFT tr
  rw [← integral_const_mul, ← integral_sub_right_eq_self (fun v : ℝ => cexp (I * z * t) *
    (f v * cexp (I * z * v))) t]
  congr 1; ext u
  simp only [ofReal_sub]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

lemma tr_contDiff {n : WithTop ℕ∞} {f : ℝ → ℂ} (hf : ContDiff ℝ n f) (t : ℝ) : ContDiff ℝ n (tr t f) :=
  hf.comp (contDiff_id.sub contDiff_const)

lemma tr_hasCompactSupport {f : ℝ → ℂ} (hfc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (tr t f) :=
  hfc.comp_homeomorph (Homeomorph.addRight (-t))

/-! ### Weil's form: Hermitian, sesquilinear, translation invariant -/

lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = conj (gammaOf ρ) := by
  unfold gammaOf reflect
  rw [map_div₀, Complex.conj_I, map_sub]
  have h : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [h, div_neg, ← neg_div]
  congr 1; ring

lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by
  unfold reflect; simp

/-- The reflection `ρ ↦ 1 − conj ρ` as a permutation of the zeros. -/
def reflectPerm : Equiv.Perm Z.carrier :=
  Function.Involutive.toPerm (fun ρ => ⟨reflect ρ, Z.reflect_mem ρ ρ.2⟩)
    (fun ρ => Subtype.ext (reflect_reflect ρ))

lemma Wsummand_reflect (f g : ℝ → ℂ) (ρ : Z.carrier) :
    Z.Wsummand g f (reflect ρ) = conj (Z.Wsummand f g ρ) := by
  unfold ZeroConfig.Wsummand
  rw [Z.mult_reflect ρ ρ.2, gammaOf_reflect, Complex.conj_conj]
  simp only [map_mul, Complex.conj_natCast, Complex.conj_conj]
  ring

/-- **Weil's form is Hermitian**: `W(g, f) = conj W(f, g)`. -/
theorem W_swap (f g : ℝ → ℂ) : Z.W g f = conj (Z.W f g) := by
  unfold ZeroConfig.W
  rw [Complex.conj_tsum, ← reflectPerm.tsum_eq]
  refine tsum_congr fun ρ => ?_
  exact Wsummand_reflect f g ρ

lemma W_add_smul {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (c : ℂ) :
    Z.W (fun u => f u + c * g u) (fun u => f u + c * g u)
      = Z.W f f + conj c * Z.W f g + c * Z.W g f + c * conj c * Z.W g g := by
  have hpt : ∀ ρ : Z.carrier, Z.Wsummand (fun u => f u + c * g u) (fun u => f u + c * g u) ρ
      = Z.Wsummand f f ρ + conj c * Z.Wsummand f g ρ + c * Z.Wsummand g f ρ
        + c * conj c * Z.Wsummand g g ρ := by
    intro ρ
    unfold ZeroConfig.Wsummand
    rw [paperFT_add_smul hf.continuous hg.continuous hfc hgc,
      paperFT_add_smul hf.continuous hg.continuous hfc hgc]
    simp only [map_add, map_mul]
    ring
  have s1 := summable_Wsummand hf hf hfc hfc
  have s2 := (summable_Wsummand hf hg hfc hgc).mul_left (conj c)
  have s3 := (summable_Wsummand hg hf hgc hfc).mul_left c
  have s4 := (summable_Wsummand hg hg hgc hgc).mul_left (c * conj c)
  unfold ZeroConfig.W
  rw [tsum_congr hpt, Summable.tsum_add ((s1.add s2).add s3) s4,
    Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left]

lemma I_mul_gammaOf (ρ : ℂ) : I * gammaOf ρ = ρ - 1 / 2 := by
  unfold gammaOf; field_simp

lemma Wsummand_tr_left (φ : ℝ → ℂ) (t : ℝ) (ρ : ℂ) :
    Z.Wsummand (tr t φ) φ ρ = Z.Wsummand φ φ ρ * cexp ((ρ - 1 / 2) * t) := by
  unfold ZeroConfig.Wsummand
  rw [paperFT_tr, ← I_mul_gammaOf]
  ring

lemma Wsummand_tr_tr (φ : ℝ → ℂ) (t : ℝ) (ρ : ℂ) :
    Z.Wsummand (tr t φ) (tr t φ) ρ = Z.Wsummand φ φ ρ := by
  unfold ZeroConfig.Wsummand
  rw [paperFT_tr, paperFT_tr, map_mul, ← Complex.exp_conj]
  have h : cexp (I * gammaOf ρ * t) * cexp (conj (I * conj (gammaOf ρ) * t)) = 1 := by
    rw [← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_conj, Complex.conj_ofReal]
    rw [show I * gammaOf ρ * t + -I * gammaOf ρ * t = 0 by ring, Complex.exp_zero]
  calc _ = (Z.mult ρ : ℂ) * paperFT φ (gammaOf ρ) * conj (paperFT φ (conj (gammaOf ρ)))
        * (cexp (I * gammaOf ρ * t) * cexp (conj (I * conj (gammaOf ρ) * t))) := by ring
    _ = _ := by rw [h, mul_one]

/-- Positivity of a 2 × 2 Hermitian form bounds its off-diagonal entry. -/
lemma norm_le_of_forall_re_nonneg {w b : ℂ}
    (h : ∀ c : ℂ, 0 ≤ (w + conj c * b + c * conj b + c * conj c * w).re) : ‖b‖ ≤ w.re := by
  by_cases hb : b = 0
  · have := h 0
    simp only [map_zero, zero_mul, add_zero, mul_zero] at this
    rw [hb, norm_zero]; exact this
  have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have hn' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  set c : ℂ := -(b / ‖b‖)
  have hc : conj c = -(conj b / ‖b‖) := by
    simp only [c, map_neg, map_div₀, Complex.conj_ofReal]
  have e1 : conj c * b = -(‖b‖ : ℂ) := by
    rw [hc, neg_mul, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  have e2 : c * conj b = -(‖b‖ : ℂ) := by
    simp only [c, neg_mul, div_mul_eq_mul_div, Complex.mul_conj']
    field_simp
  have e3 : c * conj c = 1 := by
    rw [hc]
    simp only [c, neg_mul_neg, div_mul_div_comm, Complex.mul_conj']
    field_simp
  have := h c
  rw [e1, e2, e3, one_mul] at this
  simp only [add_re, neg_re, ofReal_re] at this
  linarith

/-! ### The zero configuration as an exponential sum -/

lemma countable_carrier : Z.carrier.Countable := by
  have : Z.carrier = ⋃ n : ℤ, Z.carrier ∩ {ρ | (n : ℝ) < ρ.im ∧ ρ.im ≤ n + 1} := by
    ext ρ
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      refine ⟨⌈ρ.im⌉ - 1, h, ?_, ?_⟩
      · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
      · push_cast; linarith [Int.le_ceil ρ.im]
    · rintro ⟨n, h, -⟩; exact h
  rw [this]
  exact countable_iUnion fun n => (Z.finite_window n (n + 1)).countable

instance : Countable Z.carrier := countable_carrier.to_subtype

lemma finite_near (s₁ : ℂ) : {ρ : Z.carrier | ‖((ρ : ℂ) - 1 / 2) - s₁‖ < 1}.Finite := by
  have hw := Z.finite_window (s₁.im - 1) (s₁.im + 1)
  refine (hw.preimage Subtype.val_injective.injOn).subset fun ρ hρ => ?_
  simp only [mem_setOf_eq] at hρ
  refine ⟨ρ.2, ?_⟩
  have h1 : |(((ρ : ℂ) - 1 / 2) - s₁).im| ≤ ‖((ρ : ℂ) - 1 / 2) - s₁‖ := Complex.abs_im_le_norm _
  have h2 := abs_lt.1 (lt_of_le_of_lt h1 hρ)
  simp only [sub_im, one_div, inv_im, im_ofNat, normSq_ofNat] at h2
  simp only [mem_setOf_eq]
  constructor <;> linarith [h2.1, h2.2]

/-! ### A test function whose transform is nonzero at two given points -/

/-- A fixed smooth bump on `ℝ`, as a complex function. -/
def bump : ℝ → ℂ := fun u => ((⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) u : ℂ)

lemma bump_contDiff : ContDiff ℝ ∞ bump :=
  ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

lemma bump_hasCompactSupport : HasCompactSupport bump :=
  (ContDiffBump.hasCompactSupport _).comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero

lemma paperFT_bump_zero : paperFT bump 0 ≠ 0 := by
  have h : paperFT bump 0 = ((∫ u : ℝ, (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) u : ℝ) : ℂ) := by
    unfold paperFT bump
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact integral_ofReal
  rw [h, ofReal_ne_zero]
  exact (ContDiffBump.integral_pos _).ne'

lemma continuousAt_paperFT_zero {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ContinuousAt (paperFT f) 0 := by
  refine continuousAt_of_dominated (bound := fun u => ‖f u‖ * Real.exp |u|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z => (integrable_mul_cexp hf hfc z).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun z hz => ?_
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    rw [mem_ball_zero_iff] at hz
    have h1 : (I * z * u).re = -(z.im * u) := by simp
    rw [h1]
    have h2 : |z.im * u| ≤ |u| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz.le)
    linarith [neg_abs_le (z.im * u)]
  · exact ((hf.norm.mul (Real.continuous_exp.comp continuous_abs)).integrable_of_hasCompactSupport
      (hfc.norm.mul_right))
  · exact Eventually.of_forall fun u => by fun_prop

/-- Dilation `φ_λ(u) = bump(λ u)`. -/
def bumpScaled (l : ℝ) : ℝ → ℂ := fun u => bump (l * u)

lemma paperFT_bumpScaled {l : ℝ} (hl : 0 < l) (z : ℂ) :
    paperFT (bumpScaled l) z = (l⁻¹ : ℂ) * paperFT bump (z / l) := by
  unfold paperFT bumpScaled
  have := Measure.integral_comp_mul_left (fun v : ℝ => bump v * cexp (I * (z / l) * v)) l
  have e : ∀ u : ℝ, bump (l * u) * cexp (I * z * u) = bump (l * u) * cexp (I * (z / l) * ↑(l * u)) := by
    intro u
    congr 2
    have : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
    push_cast
    field_simp
  simp_rw [e]
  rw [this, abs_of_pos (inv_pos.2 hl), Complex.real_smul]
  push_cast; ring

lemma bumpScaled_contDiff (l : ℝ) : ContDiff ℝ ∞ (bumpScaled l) :=
  bump_contDiff.comp (contDiff_const.mul contDiff_id)

lemma bumpScaled_hasCompactSupport {l : ℝ} (hl : 0 < l) : HasCompactSupport (bumpScaled l) :=
  bump_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ l hl.ne')

/-- For any two points there is a smooth compactly supported `φ` whose transform vanishes at neither. -/
lemma exists_test_ne_zero (z w : ℂ) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ paperFT φ z ≠ 0 ∧ paperFT φ w ≠ 0 := by
  have hc := continuousAt_paperFT_zero bump_contDiff.continuous bump_hasCompactSupport
  have hlim : ∀ x : ℂ, Tendsto (fun l : ℝ => paperFT bump (x / l)) atTop (𝓝 (paperFT bump 0)) := by
    intro x
    refine hc.tendsto.comp ?_
    have : Tendsto (fun l : ℝ => (l : ℂ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have h2 := (continuous_ofReal.tendsto 0).comp h
      rw [ofReal_zero] at h2
      exact h2.congr fun l => by simp
    simpa [div_eq_mul_inv] using this.const_mul x
  have hev : ∀ x : ℂ, ∀ᶠ l : ℝ in atTop, paperFT bump (x / l) ≠ 0 := fun x =>
    (hlim x).eventually (isOpen_ne.mem_nhds paperFT_bump_zero)
  obtain ⟨l, hl, hz, hw⟩ := ((eventually_gt_atTop 0).and ((hev z).and (hev w))).exists
  refine ⟨bumpScaled l, bumpScaled_contDiff l, bumpScaled_hasCompactSupport hl, ?_, ?_⟩
  · rw [paperFT_bumpScaled hl]
    exact mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 hl.ne')) hz
  · rw [paperFT_bumpScaled hl]
    exact mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 hl.ne')) hw

/-! ### Positivity ⇒ RH -/

lemma contDiff_two_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
  hf.of_le (WithTop.coe_le_coe.2 le_top)

/-- Under positivity, `Φ(t) = W(τ_t φ, φ)` is bounded by `W(φ, φ)`. -/
lemma norm_W_tr_le (hpos : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      0 ≤ (weilDistribution (weilSquare f)).re)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    ‖Z.W (tr t φ) φ‖ ≤ (Z.W φ φ).re := by
  have hφ2 := contDiff_two_of_smooth hφ
  have htr2 := contDiff_two_of_smooth (tr_contDiff hφ t)
  have htrc := tr_hasCompactSupport hφc t
  have hWff : Z.W (tr t φ) (tr t φ) = Z.W φ φ := by
    unfold ZeroConfig.W; exact tsum_congr fun ρ => Wsummand_tr_tr φ t ρ
  apply norm_le_of_forall_re_nonneg
  intro c
  have hF : ContDiff ℝ ∞ (fun u => tr t φ u + c * φ u) := (tr_contDiff hφ t).add (contDiff_const.mul hφ)
  have hFc : HasCompactSupport (fun u => tr t φ u + c * φ u) := htrc.add (hφc.mul_left)
  have h := hpos _ hF hFc
  rw [weilDistribution_weilSquare (contDiff_two_of_smooth hF) hFc,
    W_add_smul htr2 hφ2 htrc hφc, hWff, W_swap (tr t φ) φ] at h
  exact h

/-- **Weil positivity ⇒ RH**: if `Re W(f ⋆ f̃) ≥ 0` for every smooth compactly supported `f : ℝ → ℂ`, then RH. -/
theorem riemannHypothesis_of_weil_nonneg
    (hpos : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      0 ≤ (weilDistribution (weilSquare f)).re) : RiemannHypothesis := by
  intro s hs htriv hs1
  have hstrip : 0 < s.re ∧ s.re < 1 := by
    rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
    · exact absurd h htriv
    · exact ⟨h.1, h.2.1⟩
  by_contra hne
  -- a zero with real part > 1/2
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ : Z.carrier, 1 / 2 < (ρ : ℂ).re := by
    have hsZ : s ∈ Z.carrier := ⟨hs, hstrip⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨reflect s, Z.reflect_mem s hsZ⟩, ?_⟩
      show 1 / 2 < (1 - (starRingEnd ℂ) s).re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · exact ⟨⟨s, hsZ⟩, h⟩
  obtain ⟨φ, hφ, hφc, hz, hw⟩ := exists_test_ne_zero (gammaOf ρ₀) (conj (gammaOf ρ₀))
  have hφ2 := contDiff_two_of_smooth hφ
  set a : Z.carrier → ℂ := fun ρ => Z.Wsummand φ φ ρ with hadef
  have ha : Summable fun ρ => ‖a ρ‖ := summable_norm_iff.2 (summable_Wsummand hφ2 hφ2 hφc hφc)
  have hrepr : ∀ t : ℝ, ∑' ρ : Z.carrier, a ρ * cexp (((ρ : ℂ) - 1 / 2) * t) = Z.W (tr t φ) φ := by
    intro t
    unfold ZeroConfig.W
    exact tsum_congr fun ρ => (Wsummand_tr_left φ t ρ).symm
  have hzero := exp_sum_coeff_eq_zero (fun ρ : Z.carrier => (ρ : ℂ) - 1 / 2) a
    (fun ρ ρ' h => Subtype.ext (by simpa using h))
    (fun ρ => by
      have h := Z.strip ρ ρ.2
      rw [abs_le]; simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
      constructor <;> norm_num <;> linarith [h.1, h.2])
    finite_near ha (B := (Z.W φ φ).re)
    (fun t _ => by rw [hrepr]; exact norm_W_tr_le hpos hφ hφc t) ρ₀
    (by simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)
  have hm : (Z.mult ρ₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := Z.one_le_mult ρ₀ ρ₀.2; omega)
  have : a ρ₀ ≠ 0 := by
    simp only [hadef, ZeroConfig.Wsummand]
    exact mul_ne_zero (mul_ne_zero hm hz) ((map_ne_zero _).2 hw)
  exact this hzero

/-! ### Weil's criterion -/

/-- **Weil's positivity criterion** (Weil 1952): RH holds iff `W(f ⋆ f̃) ≥ 0` (real and nonnegative) for every
`f ∈ C²_c(ℝ, ℂ)`, where `W` is the Weil distribution (arithmetic side of the explicit formula) and
`f̃(u) = conj f(−u)`. -/
theorem riemannHypothesis_iff_weil_nonneg :
    RiemannHypothesis ↔ ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
      0 ≤ weilDistribution (weilSquare f) := by
  refine ⟨fun hRH f hf hfc => weilDistribution_weilSquare_nonneg hRH hf hfc, fun h => ?_⟩
  exact riemannHypothesis_of_weil_nonneg fun f hf hfc =>
    (Complex.nonneg_iff.1 (h f (contDiff_two_of_smooth hf) hfc)).1

/-- **Weil's criterion, smooth test functions**: RH iff `Re W(f ⋆ f̃) ≥ 0` for every smooth compactly supported
`f : ℝ → ℂ`. -/
theorem riemannHypothesis_iff_weil_nonneg_smooth :
    RiemannHypothesis ↔ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      0 ≤ (weilDistribution (weilSquare f)).re := by
  refine ⟨fun hRH f hf hfc => ?_, riemannHypothesis_of_weil_nonneg⟩
  exact (Complex.nonneg_iff.1
    (weilDistribution_weilSquare_nonneg hRH (contDiff_two_of_smooth hf) hfc)).1

end LeanClassics.Weil
