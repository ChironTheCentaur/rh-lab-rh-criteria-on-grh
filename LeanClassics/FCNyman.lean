/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCNyman.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
The formal-conjectures statements and definitions in this file are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannHypothesisEquivalents.lean at commit 9097e2f9
(Copyright The Formal Conjectures Authors, Apache License, Version 2.0); the pinned file is in controls/fc_pin/.
-/
import LeanClassics.FCRHDefs
import LeanClassics.NymanConverse

/-!
# formal-conjectures' `beurling_nyman_criterion`, proved

`LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion` is formal-conjectures' statement
(`Paper/RiemannHypothesisEquivalents.lean:136` at 9097e2f9), copied verbatim
(`scripts/fc_verbatim_check.py` checks the copy): RH holds iff the real combinations
`∑ c_ν {θ_ν / x}`, `0 < θ_ν ≤ 1`, `∑ c_ν θ_ν = 0`, are dense in `L²((0, 1], ℝ)`.

Route, from `Nyman.Converse.riemannHypothesis_iff_nyman` (approximation of the constant `1`, complex coefficients):
* ⇐: density gives the approximation of `1 = 1_{(0,1]}` with real (hence complex) coefficients.
* ⇒: take real parts of Nyman's coefficients. Dilating `θ_ν ↦ θ_ν θ₀` (Beurling) turns an approximation of `1` into
  one of `1_{(0,θ₀]}` with error multiplied by `θ₀`: for `x > θ₀` every `θ_ν θ₀ / x` lies in `[0, 1)`, so the
  combination is `(θ₀ / x) ∑ c_ν θ_ν = 0` there. The combinations form a subspace `M`; a `g ⊥ M` is orthogonal to
  every `1_{(0,θ₀]}`, so `∫_{(0,θ₀]} g = 0` for all `θ₀ ∈ (0, 1]`, so `g = 0`. Hence `Mᗮ = ⊥` and `M` is dense.
-/

-- FC-VERBATIM-BEGIN opens_nyman
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

noncomputable section

namespace LeanClassics.FCRH

namespace RiemannHypothesis

section Aux

open Set Filter

/-- Lebesgue measure on `(0, 1]`. -/
abbrev μ01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma μ01_ne_top (s : Set ℝ) : μ01 s ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)).ne
    (by rw [Measure.restrict_apply' measurableSet_Ioc]; exact measure_mono inter_subset_right)

/-- The indicator `1_{(0,θ]}` as an element of `L²((0,1])`. -/
def ind (θ : ℝ) : Lp ℝ 2 μ01 := indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := θ)) (μ01_ne_top _) 1

/-- The set of formal-conjectures' Beurling–Nyman combinations (the set in the statement, verbatim). -/
def S : Set (Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
  { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }

lemma fractScalarInvSumL2_append {n m : ℕ} (c θ : Fin n → ℝ) (d φ : Fin m → ℝ) :
    fractScalarInvSumL2 (n + m) (Fin.append c d) (Fin.append θ φ) =
      fractScalarInvSumL2 n c θ + fractScalarInvSumL2 m d φ := by
  simp only [fractScalarInvSumL2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma smul_fractScalarInvSumL2 {n : ℕ} (a : ℝ) (c θ : Fin n → ℝ) :
    a • fractScalarInvSumL2 n c θ = fractScalarInvSumL2 n (fun ν => a * c ν) θ := by
  simp only [fractScalarInvSumL2, Finset.smul_sum, smul_smul]

/-- The combinations form a subspace. -/
def M : Submodule ℝ (Lp ℝ 2 μ01) where
  carrier := S
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun ν => Fin.elim0 ν, by simp, by simp [fractScalarInvSumL2]⟩
  add_mem' := by
    rintro _ _ ⟨n, c, θ, hθ, h, rfl⟩ ⟨m, d, φ, hφ, h', rfl⟩
    refine ⟨n + m, Fin.append c d, Fin.append θ φ, fun ν => ?_, ?_, fractScalarInvSumL2_append c θ d φ⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) ν
      · rw [Fin.append_left]; exact hθ i
      · rw [Fin.append_right]; exact hφ i
    · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, h, h', add_zero]
  smul_mem' := by
    rintro a _ ⟨n, c, θ, hθ, h, rfl⟩
    refine ⟨n, fun ν => a * c ν, θ, hθ, ?_, (smul_fractScalarInvSumL2 a c θ).symm⟩
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]

lemma coeFn_fractScalarInvSumL2 {n : ℕ} (c θ : Fin n → ℝ) :
    ⇑(fractScalarInvSumL2 n c θ) =ᵐ[μ01] fun x => ∑ ν, c ν * Int.fract (θ ν / x) := by
  have hk : ∀ᵐ x ∂μ01, ∀ ν : Fin n,
      (c ν • (fractScalarInv_memLp2 (θ ν)).toLp (fractScalarInv (θ ν))) x =
        c ν * Int.fract (θ ν / x) :=
    ae_all_iff.2 fun ν => by
      filter_upwards [Lp.coeFn_smul (c ν) ((fractScalarInv_memLp2 (θ ν)).toLp (fractScalarInv (θ ν))),
        (fractScalarInv_memLp2 (θ ν)).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      rfl
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun ν : Fin n => c ν • (fractScalarInv_memLp2 (θ ν)).toLp (fractScalarInv (θ ν))), hk] with x h1 h2
  simp only [fractScalarInvSumL2]
  rw [h1]
  exact Finset.sum_congr rfl fun ν _ => h2 ν

lemma norm_sq_eq_integral (F : Lp ℝ 2 μ01) : ‖F‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, (F x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- `‖1_{(0,θ₀]} − ∑ c_ν ρ_{θ_ν}‖² = ∫₀¹ (1_{(0,θ₀]} − ∑ c_ν {θ_ν/x})²`. -/
lemma norm_sq_ind_sub (θ₀ : ℝ) {n : ℕ} (c θ : Fin n → ℝ) :
    ‖ind θ₀ - fractScalarInvSumL2 n c θ‖ ^ 2 =
      ∫ x in Ioc (0 : ℝ) 1, ((Ioc 0 θ₀).indicator (fun _ => (1 : ℝ)) x -
        ∑ ν, c ν * Int.fract (θ ν / x)) ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (ind θ₀) (fractScalarInvSumL2 n c θ), coeFn_fractScalarInvSumL2 c θ,
    indicatorConstLp_coeFn (p := 2) (μ := μ01) (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := θ₀))
      (hμs := μ01_ne_top _) (c := (1 : ℝ))] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, show (ind θ₀) x = _ from h3]

lemma measurable_comb {n : ℕ} (c θ : Fin n → ℝ) :
    Measurable fun x : ℝ => ∑ ν, c ν * Int.fract (θ ν / x) :=
  Finset.measurable_fun_sum _ fun ν _ =>
    measurable_const.mul (measurable_fract.comp (measurable_const.div measurable_id))

/-- **Beurling's dilation.** If `∑ c_ν θ_ν = 0`, `0 < θ_ν ≤ 1` and `0 < θ₀ ≤ 1`, then
`∫₀¹ (1_{(0,θ₀]} − ∑ c_ν {θ_ν θ₀/x})² = θ₀ ∫₀¹ (1 − ∑ c_ν {θ_ν/y})²`. -/
lemma integral_dilate {n : ℕ} (c θ : Fin n → ℝ) (hθ : ∀ ν, θ ν ∈ Ioc (0 : ℝ) 1)
    (h : ∑ ν, c ν * θ ν = 0) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 1) :
    ∫ x in Ioc (0 : ℝ) 1, ((Ioc 0 θ₀).indicator (fun _ => (1 : ℝ)) x -
        ∑ ν, c ν * Int.fract ((θ ν * θ₀) / x)) ^ 2 =
      θ₀ * ∫ y in Ioc (0 : ℝ) 1, (1 - ∑ ν, c ν * Int.fract (θ ν / y)) ^ 2 := by
  set G : ℝ → ℝ := fun y => (1 - ∑ ν, c ν * Int.fract (θ ν / y)) ^ 2 with hG
  set F : ℝ → ℝ := fun x => ((Ioc 0 θ₀).indicator (fun _ => (1 : ℝ)) x -
        ∑ ν, c ν * Int.fract ((θ ν * θ₀) / x)) ^ 2 with hF
  have key : ∀ x : ℝ, (Ioc (0 : ℝ) 1).indicator F x = (Ioc (0 : ℝ) 1).indicator G (x / θ₀) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [indicator_of_notMem (fun hm => by linarith [hm.1]),
        indicator_of_notMem (fun hm => by
          have : x / θ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx h0.le
          linarith [hm.1])]
    rcases le_or_gt x θ₀ with hxθ | hxθ
    · have hm : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, hxθ.trans h1⟩
      have hm' : x / θ₀ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx h0, (div_le_one h0).2 hxθ⟩
      rw [indicator_of_mem hm, indicator_of_mem hm']
      have e : ∀ ν, θ ν * θ₀ / x = θ ν / (x / θ₀) := fun ν => by field_simp
      simp only [hF, hG, indicator_of_mem (show x ∈ Ioc 0 θ₀ from ⟨hx, hxθ⟩), e]
    · have hm' : x / θ₀ ∉ Ioc (0 : ℝ) 1 := fun hm => by
        have := hm.2; rw [div_le_one h0] at this; linarith
      rw [indicator_of_notMem hm']
      by_cases hm : x ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hm]
        simp only [hF, indicator_of_notMem (show x ∉ Ioc 0 θ₀ from fun h' => by linarith [h'.2])]
        have hfr : ∀ ν, Int.fract ((θ ν * θ₀) / x) = (θ ν * θ₀) / x := by
          intro ν
          rw [Int.fract_eq_self]
          refine ⟨div_nonneg (mul_nonneg (hθ ν).1.le h0.le) hx.le, ?_⟩
          rw [div_lt_one hx]
          calc θ ν * θ₀ ≤ 1 * θ₀ := mul_le_mul_of_nonneg_right (hθ ν).2 h0.le
            _ = θ₀ := one_mul _
            _ < x := hxθ
        simp only [hfr]
        have : ∑ ν, c ν * (θ ν * θ₀ / x) = (θ₀ / x) * ∑ ν, c ν * θ ν := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_; ring
        rw [this, h]; ring
      · rw [indicator_of_notMem hm]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine (integral_congr_ae (Eventually.of_forall key)).trans ?_
  rw [Measure.integral_comp_div (fun y => (Ioc (0 : ℝ) 1).indicator G y) θ₀, abs_of_pos h0,
    smul_eq_mul]

/-- Under RH, every `1_{(0,θ₀]}`, `0 < θ₀ ≤ 1`, is in the closure of the combinations. -/
lemma exists_near_ind (hRH : _root_.RiemannHypothesis) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ m ∈ M, ‖ind θ₀ - m‖ < ε := by
  obtain ⟨n, c, θ, hθ, hsum, hint⟩ := Nyman.Converse.nyman_of_riemannHypothesis hRH (ε ^ 2) (by positivity)
  set c' : Fin n → ℝ := fun ν => (c ν).re with hc'
  have hθ' : ∀ ν, θ ν ∈ Ioc (0 : ℝ) 1 := fun ν => hθ ν
  have hsum' : ∑ ν, c' ν * θ ν = 0 := by
    have := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] at this
    exact this
  -- real parts: the real error is at most the complex one, pointwise
  have hbound : ∀ x : ℝ, ‖1 - ∑ ν, c ν * ((Int.fract (θ ν / x) : ℝ) : ℂ)‖ ≤ 1 + ∑ ν, ‖c ν‖ := by
    intro x
    refine (norm_sub_le _ _).trans (add_le_add (by simp) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  have hmeasC : Measurable fun x : ℝ => ‖1 - ∑ ν, c ν * ((Int.fract (θ ν / x) : ℝ) : ℂ)‖ ^ 2 := by
    refine (Measurable.norm (measurable_const.sub (Finset.measurable_fun_sum _ fun ν _ =>
      measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_fract.comp (measurable_const.div measurable_id)))))).pow_const 2
  have hintC : IntegrableOn (fun x : ℝ => ‖1 - ∑ ν, c ν * ((Int.fract (θ ν / x) : ℝ) : ℂ)‖ ^ 2)
      (Ioc (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeasC.aestronglyMeasurable
      (M := (1 + ∑ ν, ‖c ν‖) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have hpt : ∀ x : ℝ, (1 - ∑ ν, c' ν * Int.fract (θ ν / x)) ^ 2 ≤
      ‖1 - ∑ ν, c ν * ((Int.fract (θ ν / x) : ℝ) : ℂ)‖ ^ 2 := by
    intro x
    have hre : (1 - ∑ ν, c ν * ((Int.fract (θ ν / x) : ℝ) : ℂ)).re = 1 - ∑ ν, c' ν * Int.fract (θ ν / x) := by
      simp only [Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.re_mul_ofReal, hc']
    rw [← hre, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hI : ∫ y in Ioc (0 : ℝ) 1, (1 - ∑ ν, c' ν * Int.fract (θ ν / y)) ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hintC
      (Eventually.of_forall hpt)) hint
  have hI0 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, (1 - ∑ ν, c' ν * Int.fract (θ ν / y)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  refine ⟨fractScalarInvSumL2 n c' (fun ν => θ ν * θ₀), ⟨n, c', fun ν => θ ν * θ₀, fun ν => ?_, ?_, rfl⟩, ?_⟩
  · exact ⟨mul_pos (hθ' ν).1 h0, (mul_le_mul (hθ' ν).2 h1 h0.le zero_le_one).trans_eq (one_mul 1)⟩
  · simp only [← mul_assoc, ← Finset.sum_mul, hsum', zero_mul]
  · have hsq : ‖ind θ₀ - fractScalarInvSumL2 n c' (fun ν => θ ν * θ₀)‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_ind_sub, integral_dilate c' θ hθ' hsum' h0 h1]
      calc θ₀ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hI0
        _ < ε ^ 2 := by rw [one_mul]; exact hI
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- If `g` is integrable on `(0, 1]` and `∫_{(0,θ]} g = 0` for every `θ ∈ (0, 1]`, then `g = 0` a.e. on `(0, 1]`
(Dynkin's π-λ theorem on the intervals `(l, u]`). -/
lemma ae_zero_of_integral_Ioc {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1))
    (h : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫ x in Ioc 0 θ, g x = 0) : g =ᵐ[μ01] 0 := by
  set k := (Ioc (0 : ℝ) 1).indicator g with hkdef
  have hk : Integrable k := hg.integrable_indicator measurableSet_Ioc
  have hΦ : ∀ t : ℝ, ∫ x in (0 : ℝ)..t, k x = 0 := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [intervalIntegral.integral_of_ge ht, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        indicator_of_notMem (fun hm => by linarith [hm.1, hx.2]) _
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [intervalIntegral.integral_of_le ht.le,
        setIntegral_congr_fun measurableSet_Ioc fun x hx => indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans ht1⟩) g]
      exact h t ⟨ht, ht1⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) hk.intervalIntegrable
        hk.intervalIntegrable, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le ht1.le,
        setIntegral_congr_fun measurableSet_Ioc fun x hx => indicator_of_mem hx g,
        h 1 ⟨one_pos, le_rfl⟩, zero_add]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        indicator_of_notMem (fun hm => by linarith [hm.2, hx.1]) _
  have htot : ∫ x, k x = 0 := by
    rw [hkdef, integral_indicator measurableSet_Ioc]
    exact h 1 ⟨one_pos, le_rfl⟩
  have hall : ∀ s, MeasurableSet s → ∫ x in s, k x = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ => ∫ x in s, k x = 0)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ))
      (by simpa using isPiSystem_Ioc (id : ℝ → ℝ) id) (by simp) ?_ ?_ ?_
    · rintro _ ⟨l, u, hlu, rfl⟩
      rw [← intervalIntegral.integral_of_le hlu.le,
        ← intervalIntegral.integral_interval_sub_left (a := 0) hk.intervalIntegrable hk.intervalIntegrable,
        hΦ, hΦ, sub_zero]
    · intro t ht hzero
      rw [setIntegral_compl ht hk, htot, hzero, sub_zero]
    · intro f hd hfm hf
      rw [integral_iUnion hfm hd hk.integrableOn]
      simp [hf]
  have hk0 : k =ᵐ[volume] 0 := hk.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs
  refine (ae_restrict_iff' measurableSet_Ioc).2 (hk0.mono fun x hx hxm => ?_)
  rw [Pi.zero_apply, ← indicator_of_mem hxm g]
  exact hx

/-- Under RH, the orthogonal complement of the combinations is trivial. -/
lemma orthogonal_eq_bot (hRH : _root_.RiemannHypothesis) : Mᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hind : ∀ θ ∈ Ioc (0 : ℝ) 1, inner ℝ (ind θ) g = 0 := by
    intro θ hθ
    by_contra hne
    set a := |inner ℝ (ind θ) g| with ha_def
    have ha : 0 < a := abs_pos.2 hne
    obtain ⟨m, hm, hd⟩ := exists_near_ind hRH hθ.1 hθ.2 (ε := a / (‖g‖ + 1)) (by positivity)
    have h0 : inner ℝ m g = 0 := Submodule.inner_right_of_mem_orthogonal hm hg
    have he : inner ℝ (ind θ) g = inner ℝ (ind θ - m) g := by rw [inner_sub_left, h0, sub_zero]
    have hle : a ≤ ‖ind θ - m‖ * ‖g‖ := by
      rw [ha_def, he]; exact abs_real_inner_le_norm _ _
    have hlt : ‖ind θ - m‖ * ‖g‖ < a := by
      calc ‖ind θ - m‖ * ‖g‖ ≤ (a / (‖g‖ + 1)) * ‖g‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
        _ < a := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg g]
    linarith
  have hint : Integrable (⇑g) μ01 := (Lp.memLp g).integrable one_le_two
  have hzero : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫ x in Ioc 0 θ, g x = 0 := by
    intro θ hθ
    have := hind θ hθ
    rw [ind, MeasureTheory.L2.inner_indicatorConstLp_one, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (Ioc_subset_Ioc_right hθ.2)] at this
    exact this
  exact Lp.eq_zero_iff_ae_eq_zero.2 (ae_zero_of_integral_Ioc hint hzero)

/-- Density gives Nyman's approximation of `1`. -/
lemma riemannHypothesis_of_dense (hD : Dense S) : _root_.RiemannHypothesis := by
  refine Nyman.riemannHypothesis_of_nyman fun ε hε => ?_
  obtain ⟨_, hball, ⟨n, c, θ, hθ, h, rfl⟩⟩ :=
    Metric.dense_iff.1 hD (ind 1) (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  refine ⟨n, fun ν => (c ν : ℂ), θ, fun ν => hθ ν, ?_, ?_⟩
  · have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this
    exact this
  · have hn : ‖ind 1 - fractScalarInvSumL2 n c θ‖ ^ 2 < ε := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
      calc ‖ind 1 - fractScalarInvSumL2 n c θ‖ ^ 2 < Real.sqrt ε ^ 2 :=
            pow_lt_pow_left₀ hball (norm_nonneg _) two_ne_zero
        _ = ε := Real.sq_sqrt hε.le
    rw [norm_sq_ind_sub] at hn
    refine lt_of_eq_of_lt ?_ hn
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only
    rw [indicator_of_mem hx]
    have e : (1 : ℂ) - ∑ ν, (c ν : ℂ) * ((Int.fract (θ ν / x) : ℝ) : ℂ) =
        ((1 - ∑ ν, c ν * Int.fract (θ ν / x) : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Aux

/-- **Beurling–Nyman criterion** (formal-conjectures' statement, verbatim). The Riemann Hypothesis is equivalent to
the density in `L²(0, 1)` of the real combinations `∑ c_ν {θ_ν / x}`, `0 < θ_ν ≤ 1`, `∑ c_ν θ_ν = 0`. -/
-- FC-VERBATIM-BEGIN beurling_nyman_criterion
theorem beurling_nyman_criterion : RiemannHypothesis ↔
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := by
-- FC-VERBATIM-END
  constructor
  · intro hRH
    change Dense (M : Set (Lp ℝ 2 μ01))
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact orthogonal_eq_bot hRH
  · exact riemannHypothesis_of_dense

end RiemannHypothesis

end LeanClassics.FCRH
