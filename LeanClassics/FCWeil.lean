/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCWeil.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
The formal-conjectures statements and definitions in this file are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannHypothesisEquivalents.lean at commit 9097e2f9
(Copyright The Formal Conjectures Authors, Apache License, Version 2.0); the pinned file is in controls/fc_pin/.
-/
import LeanClassics.FCWeilBridge

/-!
# formal-conjectures' `weil_positivity_criterion`, proved

The theorem at the end of this file is formal-conjectures' `weil_positivity_criterion`
(`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`, commit 9097e2f9), statement copied verbatim
(checked by `scripts/fc_verbatim_check.py`); its definitions are the verbatim copies in `LeanClassics.FCRHDefs`.

Route.
* `LeanClassics.FCWeilBridge`: for `f ∈ C²_c(ℝ, ℂ)`, zeta23's Weil distribution (the explicit formula's arithmetic
  side, `= Σ_ρ m_ρ h(γ_ρ)` by zeta23's proved explicit formula) is `h(i/2) + h(−i/2) − primeC − archC`, and on real
  `g ⋆ g(−·)` the last two are FC's `Σ_p weilNonArchimedean` and `weilArchimedean`. On test functions the pole
  terms vanish, so `W(g ⋆ g̃) = −(FC's sum)`.
* RH ⇒ FC: `W(f ⋆ f̃) ≥ 0` under RH (`LeanClassics.Weil.weilDistribution_weilSquare_nonneg`).
* FC ⇒ RH: a complex test function `f = a + i b` has `Re W(f ⋆ f̃) = W(a ⋆ ã) + W(b ⋆ b̃)` (the cross term
  `W(a, b)` is real), so FC's hypothesis gives `Re W(f ⋆ f̃) ≥ 0` for every complex smooth compactly supported `f`
  with `h_f(±i/2) = 0`. The converse of `LeanClassics.WeilConverse` is rerun with that restricted hypothesis: its
  test function `φ` is replaced by `τ_{−1}φ + τ_1φ − 2 cosh(1/2) φ`, whose transform is `(2 cos z − 2 cosh(1/2)) h_φ(z)`,
  zero at `±i/2` and nonzero at every `γ_ρ` (`|Im γ_ρ| < 1/2`).
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate ContDiff Convolution CompactlySupported

namespace LeanClassics.FCWeilProof

open Zeta23 Zeta23.EF LeanClassics.FCWeilArch LeanClassics.Weil LeanClassics.FCWeilBridge
open LeanClassics.FCRH.RiemannHypothesis (weilArchimedean weilNonArchimedean IsTestFunction)

/-- FC's quantity `weilArchimedean G + Σ_p weilNonArchimedean p G`. -/
def Q (G : ℝ → ℝ) : ℝ := weilArchimedean G + ∑' p : Nat.Primes, weilNonArchimedean p G

/-- The test condition `h_f(±i/2) = 0`. -/
def Test (f : ℝ → ℂ) : Prop := paperFT f (I / 2) = 0 ∧ paperFT f (-I / 2) = 0

/-! ### `W(g ⋆ g̃) = −Q` for real test functions -/

lemma weilDistribution_ofReal_eq {G : ℝ → ℝ} (hk2 : ContDiff ℝ 2 (fun x => (G x : ℂ)))
    (hkc : HasCompactSupport (fun x => (G x : ℂ))) :
    weilDistribution (fun x => (G x : ℂ))
      = (((∫ x, G x * Real.exp (-x / 2)) + (∫ x, G x * Real.exp (x / 2)) - Q G : ℝ) : ℂ) := by
  have hG : HasCompactSupport G := by
    have := hkc.comp_left (g := Complex.re) (by simp)
    simpa [Function.comp_def] using this
  rw [weilDistribution_eq hk2 hkc, paperFT_ofReal_I_half, paperFT_ofReal_neg_I_half, primeC_ofReal hG,
    archC_ofReal, Q]
  push_cast; ring

lemma ofReal_contDiff {n : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (fun x => (a x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ha

lemma ofReal_hasCompactSupport {a : ℝ → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (fun x => (a x : ℂ)) :=
  ha.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

/-- For a real test function `a`, `W(a ⋆ ã) = −Q(a ⋆ a(−·))`. -/
theorem weilSquare_ofReal_eq {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hac : HasCompactSupport a)
    (ht : Test (fun x => (a x : ℂ))) :
    weilDistribution (weilSquare (fun x => (a x : ℂ))) = -((Q (a ⋆ fun y => a (-y)) : ℝ) : ℂ) := by
  have hA := ofReal_contDiff ha
  have hAc := ofReal_hasCompactSupport hac
  have hk2 := weilSquare_contDiff hA hAc
  have hkc := weilSquare_hasCompactSupport (f := fun x => (a x : ℂ)) hAc
  have hz : ∀ z : ℂ, z = I / 2 ∨ z = -I / 2 → paperFT (weilSquare (fun x => (a x : ℂ))) z = 0 := by
    intro z hz
    rw [weilSquare, paperFT_weilTest hA.continuous hA.continuous hAc hAc]
    rcases hz with rfl | rfl
    · rw [ht.1, zero_mul]
    · rw [ht.2, zero_mul]
  have e1 := hz _ (Or.inl rfl)
  have e2 := hz _ (Or.inr rfl)
  rw [weilSquare_ofReal] at hk2 hkc e1 e2 ⊢
  rw [weilDistribution_ofReal_eq hk2 hkc]
  rw [paperFT_ofReal_I_half, Complex.ofReal_eq_zero] at e1
  rw [paperFT_ofReal_neg_I_half, Complex.ofReal_eq_zero] at e2
  rw [e1, e2]; push_cast; ring

/-- For real `a, b`, `W(a, b)` is real. -/
lemma W_ofReal_im {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) :
    (Z.W (fun x => (a x : ℂ)) (fun x => (b x : ℂ))).im = 0 := by
  have hA := ofReal_contDiff ha
  have hB := ofReal_contDiff hb
  have hAc := ofReal_hasCompactSupport hac
  have hBc := ofReal_hasCompactSupport hbc
  have hk2 := weilTest_contDiff hA hB.continuous hAc
  have hkc := weilTest_hasCompactSupport hAc hBc
  rw [← weilDistribution_weilTest hA hB hAc hBc]
  have e : weilTest (fun x => (a x : ℂ)) (fun x => (b x : ℂ)) = fun x => ((∫ t, a t * b (t - x) : ℝ) : ℂ) :=
    funext (weilTest_ofReal a b)
  rw [e] at hk2 hkc ⊢
  rw [weilDistribution_ofReal_eq hk2 hkc, Complex.ofReal_im]

/-! ### Complex test functions from real ones -/

lemma paperFT_I_half_eq (f : ℝ → ℂ) :
    paperFT f (I / 2) = ∫ x, f x * (Real.exp (-x / 2) : ℂ) := by
  rw [paperFT]; congr 1; ext u
  have : I * (I / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
  rw [this, ← Complex.ofReal_exp]

lemma paperFT_neg_I_half_eq (f : ℝ → ℂ) :
    paperFT f (-I / 2) = ∫ x, f x * (Real.exp (x / 2) : ℂ) := by
  rw [paperFT]; congr 1; ext u
  have : I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
  rw [this, ← Complex.ofReal_exp]

lemma integrable_mul_exp {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (c : ℝ) :
    Integrable (fun x : ℝ => f x * (Real.exp (c * x) : ℂ)) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hfc.mul_right

lemma test_re_im {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (ht : Test f) :
    Test (fun x => ((f x).re : ℂ)) ∧ Test (fun x => ((f x).im : ℂ)) := by
  have i1 := integrable_mul_exp hf hfc (-1 / 2)
  have i2 := integrable_mul_exp hf hfc (1 / 2)
  have e1 : ∀ x : ℝ, -1 / 2 * x = -x / 2 := fun x => by ring
  have e2 : ∀ x : ℝ, 1 / 2 * x = x / 2 := fun x => by ring
  simp only [e1, e2] at i1 i2
  obtain ⟨h1, h2⟩ := ht
  rw [paperFT_I_half_eq] at h1
  rw [paperFT_neg_I_half_eq] at h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [paperFT_ofReal_I_half, Complex.ofReal_eq_zero]
    have := integral_re i1; rw [h1] at this
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.zero_re] at this
    exact this
  · rw [paperFT_ofReal_neg_I_half, Complex.ofReal_eq_zero]
    have := integral_re i2; rw [h2] at this
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.zero_re] at this
    exact this
  · rw [paperFT_ofReal_I_half, Complex.ofReal_eq_zero]
    have := integral_im i1; rw [h1] at this
    simp only [RCLike.im_to_complex, Complex.im_mul_ofReal, Complex.zero_im] at this
    exact this
  · rw [paperFT_ofReal_neg_I_half, Complex.ofReal_eq_zero]
    have := integral_im i2; rw [h2] at this
    simp only [RCLike.im_to_complex, Complex.im_mul_ofReal, Complex.zero_im] at this
    exact this

/-- A real smooth compactly supported function, as FC's `C_c(ℝ, ℝ)`. -/
def toCc {a : ℝ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) : C_c(ℝ, ℝ) := ⟨⟨a, ha⟩, hac⟩

/-- FC's right-hand side gives `Re W(f ⋆ f̃) ≥ 0` for every complex smooth compactly supported test function. -/
theorem re_nonneg_of_FC
    (hFC : ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g → Q (g ⋆ fun x ↦ g (-x)) ≤ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (ht : Test f) :
    0 ≤ (weilDistribution (weilSquare f)).re := by
  set a : ℝ → ℝ := fun x => (f x).re with hadef
  set b : ℝ → ℝ := fun x => (f x).im with hbdef
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hf
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hf
  have hac : HasCompactSupport a := hfc.comp_left (g := Complex.re) Complex.zero_re
  have hbc : HasCompactSupport b := hfc.comp_left (g := Complex.im) Complex.zero_im
  have ha2 := contDiff_two_of_smooth (ofReal_contDiff ha)
  have hb2 := contDiff_two_of_smooth (ofReal_contDiff hb)
  have ha2' : ContDiff ℝ 2 a := ha.of_le (WithTop.coe_le_coe.2 le_top)
  have hb2' : ContDiff ℝ 2 b := hb.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hta, htb⟩ := test_re_im hf.continuous hfc ht
  have hsplit : f = fun u => (a u : ℂ) + I * (b u : ℂ) := by
    funext u; simp only [hadef, hbdef]; rw [mul_comm]; exact (Complex.re_add_im (f u)).symm
  have hQ : ∀ (c : ℝ → ℝ), ContDiff ℝ ∞ c → HasCompactSupport c → Test (fun x => (c x : ℂ)) →
      0 ≤ (weilDistribution (weilSquare (fun x => (c x : ℂ)))).re := by
    intro c hc hcc htc
    rw [weilSquare_ofReal_eq (hc.of_le (WithTop.coe_le_coe.2 le_top)) hcc htc, Complex.neg_re,
      Complex.ofReal_re, neg_nonneg]
    have := hFC (toCc hc.continuous hcc) hc ((isTestFunction_iff c).2 htc)
    exact this
  have hW : weilDistribution (weilSquare f)
      = weilDistribution (weilSquare (fun x => (a x : ℂ))) + weilDistribution (weilSquare (fun x => (b x : ℂ))) := by
    have hfc' : HasCompactSupport (fun x => (a x : ℂ)) := ofReal_hasCompactSupport hac
    have hgc' : HasCompactSupport (fun x => (b x : ℂ)) := ofReal_hasCompactSupport hbc
    rw [weilDistribution_weilSquare ha2 hfc', weilDistribution_weilSquare hb2 hgc', hsplit,
      weilDistribution_weilSquare (by rw [← hsplit]; exact contDiff_two_of_smooth hf)
        (by rw [← hsplit]; exact hfc),
      W_add_smul ha2 hb2 hfc' hgc', W_swap (fun x => (a x : ℂ)) (fun x => (b x : ℂ))]
    have hr := W_ofReal_im ha2' hb2' hac hbc
    set w := Z.W (fun x => (a x : ℂ)) (fun x => (b x : ℂ))
    have hw : conj w = w := Complex.conj_eq_iff_im.2 hr
    rw [hw, Complex.conj_I]
    have : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
    rw [this]; ring
  rw [hW, Complex.add_re]
  exact add_nonneg (hQ a ha hac hta) (hQ b hb hbc htb)

/-! ### The restricted converse -/

lemma test_tr_add {φ : ℝ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (ht : Test φ) (t : ℝ) (c : ℂ) :
    Test (fun u => tr t φ u + c * φ u) := by
  have htr : Continuous (tr t φ) := hφ.comp (continuous_id.sub continuous_const)
  constructor
  · rw [paperFT_add_smul htr hφ (tr_hasCompactSupport hφc t) hφc, paperFT_tr, ht.1]; ring
  · rw [paperFT_add_smul htr hφ (tr_hasCompactSupport hφc t) hφc, paperFT_tr, ht.2]; ring

lemma norm_W_tr_le_test (hpos : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → Test f →
      0 ≤ (weilDistribution (weilSquare f)).re)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (htφ : Test φ) (t : ℝ) :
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
  have h := hpos _ hF hFc (test_tr_add hφ.continuous hφc htφ t c)
  rw [weilDistribution_weilSquare (contDiff_two_of_smooth hF) hFc,
    W_add_smul htr2 hφ2 htrc hφc, hWff, W_swap (tr t φ) φ] at h
  exact h

/-- The multiplier `e^{−iz} + e^{iz} − 2 cosh(1/2) = 2 cos z − 2 cosh(1/2)`. -/
def mult (z : ℂ) : ℂ := cexp (I * z * ((-1 : ℝ) : ℂ)) + 1 * cexp (I * z * ((1 : ℝ) : ℂ)) + (-2 * Complex.cosh (1 / 2))

lemma mult_eq (z : ℂ) : mult z = 2 * (Complex.cos z - Complex.cos (1 / 2 * I)) := by
  rw [mult, Complex.cos_mul_I, Complex.cos]
  push_cast
  ring_nf

lemma mult_I_half : mult (I / 2) = 0 := by
  rw [mult_eq, show I / 2 = 1 / 2 * I by ring]; ring

lemma mult_neg_I_half : mult (-I / 2) = 0 := by
  rw [mult_eq, show -I / 2 = -(1 / 2 * I) by ring, Complex.cos_neg]; ring

lemma mult_ne_zero {z : ℂ} (hz : |z.im| < 1 / 2) : mult z ≠ 0 := by
  rw [mult_eq]
  intro h
  have h' : Complex.cos z = Complex.cos (1 / 2 * I) := by
    have := mul_eq_zero.1 h
    rcases this with h2 | h2
    · norm_num at h2
    · exact sub_eq_zero.1 h2
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 h'
  · have := congrArg Complex.im hk
    simp at this
    rw [abs_lt] at hz; linarith
  · have := congrArg Complex.im hk
    simp at this
    rw [abs_lt] at hz; linarith

lemma im_gammaOf (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := by
  have h := congrArg Complex.re (I_mul_gammaOf ρ)
  simp at h
  linarith

/-- **Weil positivity on test functions ⇒ RH.** -/
theorem riemannHypothesis_of_weil_nonneg_test
    (hpos : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → Test f →
      0 ≤ (weilDistribution (weilSquare f)).re) : RiemannHypothesis := by
  intro s hs htriv hs1
  have hstrip : 0 < s.re ∧ s.re < 1 := by
    rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
    · exact absurd h htriv
    · exact ⟨h.1, h.2.1⟩
  by_contra hne
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ : Z.carrier, 1 / 2 < (ρ : ℂ).re := by
    have hsZ : s ∈ Z.carrier := ⟨hs, hstrip⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨reflect s, Z.reflect_mem s hsZ⟩, ?_⟩
      show 1 / 2 < (1 - (starRingEnd ℂ) s).re
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · exact ⟨⟨s, hsZ⟩, h⟩
  have hρ1 : (ρ₀ : ℂ).re < 1 := ρ₀.2.2.2
  have hz0 : |(gammaOf ρ₀).im| < 1 / 2 := by
    rw [im_gammaOf, abs_lt]; constructor <;> linarith
  have hw0 : |(conj (gammaOf ρ₀)).im| < 1 / 2 := by
    rw [Complex.conj_im, abs_neg]; exact hz0
  obtain ⟨φ₀, hφ₀, hφ₀c, hz, hw⟩ := exists_test_ne_zero (gammaOf ρ₀) (conj (gammaOf ρ₀))
  -- φ = τ_{−1} φ₀ + τ_1 φ₀ − 2 cosh(1/2) φ₀
  set φ₁ : ℝ → ℂ := fun u => tr (-1) φ₀ u + 1 * tr 1 φ₀ u with hφ₁
  set φ : ℝ → ℂ := fun u => φ₁ u + (-2 * Complex.cosh (1 / 2)) * φ₀ u with hφdef
  have hφ₁s : ContDiff ℝ ∞ φ₁ := (tr_contDiff hφ₀ _).add (contDiff_const.mul (tr_contDiff hφ₀ _))
  have hφ₁c : HasCompactSupport φ₁ := (tr_hasCompactSupport hφ₀c _).add (tr_hasCompactSupport hφ₀c _).mul_left
  have hφ : ContDiff ℝ ∞ φ := hφ₁s.add (contDiff_const.mul hφ₀)
  have hφc : HasCompactSupport φ := hφ₁c.add hφ₀c.mul_left
  have hFT : ∀ z, paperFT φ z = mult z * paperFT φ₀ z := by
    intro z
    rw [hφdef, paperFT_add_smul hφ₁s.continuous hφ₀.continuous hφ₁c hφ₀c, hφ₁,
      paperFT_add_smul (tr_contDiff hφ₀ _).continuous (tr_contDiff hφ₀ _).continuous
        (tr_hasCompactSupport hφ₀c _) (tr_hasCompactSupport hφ₀c _), paperFT_tr, paperFT_tr, mult]
    ring
  have htφ : Test φ := ⟨by rw [hFT, mult_I_half, zero_mul], by rw [hFT, mult_neg_I_half, zero_mul]⟩
  have hzφ : paperFT φ (gammaOf ρ₀) ≠ 0 := by rw [hFT]; exact mul_ne_zero (mult_ne_zero hz0) hz
  have hwφ : paperFT φ (conj (gammaOf ρ₀)) ≠ 0 := by rw [hFT]; exact mul_ne_zero (mult_ne_zero hw0) hw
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
    (fun t _ => by rw [hrepr]; exact norm_W_tr_le_test hpos hφ hφc htφ t) ρ₀
    (by simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)
  have hm : (Z.mult ρ₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := Z.one_le_mult ρ₀ ρ₀.2; omega)
  have : a ρ₀ ≠ 0 := by
    simp only [hadef, ZeroConfig.Wsummand]
    exact mul_ne_zero (mul_ne_zero hm hzφ) ((map_ne_zero _).2 hwφ)
  exact this hzero

/-- RH ⇒ FC's right-hand side. -/
theorem Q_nonpos_of_RH (hRH : RiemannHypothesis) (g : C_c(ℝ, ℝ)) (hg : ContDiff ℝ ∞ g)
    (ht : IsTestFunction g) : Q (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
  have hg2 : ContDiff ℝ 2 (g : ℝ → ℝ) := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have h := weilDistribution_weilSquare_nonneg hRH (contDiff_two_of_smooth (ofReal_contDiff hg))
    (ofReal_hasCompactSupport g.hasCompactSupport)
  rw [weilSquare_ofReal_eq hg2 g.hasCompactSupport ((isTestFunction_iff g).1 ht),
    ← Complex.ofReal_neg, Complex.zero_le_real] at h
  linarith

end LeanClassics.FCWeilProof

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens_weil
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

namespace RiemannHypothesis

/-- **Weil's Positivity Criterion** (formal-conjectures' statement, verbatim). -/
-- FC-VERBATIM-BEGIN weil_positivity_criterion
theorem weil_positivity_criterion :
    RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
-- FC-VERBATIM-END
  constructor
  · exact fun hRH g hg ht => LeanClassics.FCWeilProof.Q_nonpos_of_RH hRH g hg ht
  · intro h
    exact LeanClassics.FCWeilProof.riemannHypothesis_of_weil_nonneg_test fun f hf hfc ht =>
      LeanClassics.FCWeilProof.re_nonneg_of_FC h hf hfc ht

end RiemannHypothesis

end LeanClassics.FCRH
