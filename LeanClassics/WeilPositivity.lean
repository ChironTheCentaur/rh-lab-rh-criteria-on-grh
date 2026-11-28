/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeilPositivity.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
import Zeta23.WeilEF.Main
import LeanClassics.TrivialZeros

/-!
# Weil's positivity criterion: definitions and RH ⇒ positivity

Weil (1952): RH holds iff the Weil distribution is nonnegative on every function of the form `f ⋆ f̃`,
`f̃(u) = conj f(−u)`.

* `weilDistribution k` is the arithmetic side of the Guinand–Weil explicit formula in the form of
  Iwaniec–Kowalski Thm 5.12 (zeta23's `Zeta23.EF.literatureRHS`, h := paperFT k, h(z) = ∫ k(u) e^{izu} du):
  `h(i/2) + h(−i/2) − Σ_n Λ(n) n^{−1/2} (k(log n) + k(−log n)) + (1/2π) ∫ h(r) [Re ψ(1/4 + ir/2) − log π] dr`.
* `weilSquare f = f ⋆ f̃` (zeta23's `Zeta23.EF.weilTest f f`).
* The explicit formula itself is zeta23's `Zeta23.WeilEF.EF_lit_zetaZeroConfig` (C²_c test functions).

This file proves `weilDistribution (f ⋆ f̃) = Σ_ρ m_ρ h_f(γ_ρ) conj(h_f(conj γ_ρ))` (Weil's form `W(f,f)`) and the
direction RH ⇒ positivity. The converse is in `LeanClassics.WeilConverse`.
-/

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace LeanClassics.Weil

open Zeta23 Zeta23.EF

/-- **The Weil distribution** (arithmetic side of the Guinand–Weil explicit formula, Iwaniec–Kowalski Thm 5.12):
`W(k) = h(i/2) + h(−i/2) − Σ_{n≥1} Λ(n) n^{−1/2} (k(log n) + k(−log n))
  + (1/2π) ∫_ℝ h(r) [Re Γ'/Γ(1/4 + ir/2) − log π] dr`, with `h(z) = ∫ k(u) e^{izu} du`. -/
def weilDistribution (k : ℝ → ℂ) : ℂ := literatureRHS k

/-- `f ⋆ f̃`, where `f̃(u) = conj (f (−u))`: `(f ⋆ f̃)(x) = ∫ f(t) conj(f(t − x)) dt`. -/
def weilSquare (f : ℝ → ℂ) : ℝ → ℂ := weilTest f f

lemma weilSquare_apply (f : ℝ → ℂ) (x : ℝ) :
    weilSquare f x = ∫ t : ℝ, f t * conj (f (t - x)) := by
  simp only [weilSquare, weilTest, convolution_def, ContinuousLinearMap.mul_apply', tilde, neg_sub]

lemma weilSquare_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ContDiff ℝ 2 (weilSquare f) :=
  weilTest_contDiff hf hf.continuous hfc

lemma weilSquare_hasCompactSupport {f : ℝ → ℂ} (hfc : HasCompactSupport f) :
    HasCompactSupport (weilSquare f) :=
  weilTest_hasCompactSupport hfc hfc

/-- The zero configuration of ζ: the nontrivial zeros with their analytic orders. -/
abbrev Z : ZeroConfig := zetaZeroConfig

/-- `W(f,g) = Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))` is the zero side of the explicit formula for `f ⋆ g̃`:
termwise, `m_ρ h_{f⋆g̃}(γ_ρ)`. -/
lemma Wsummand_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (ρ : ℂ) :
    Z.Wsummand f g ρ = (Z.mult ρ : ℂ) * paperFT (weilTest f g) (gammaOf ρ) := by
  rw [ZeroConfig.Wsummand, paperFT_weilTest hf hg hfc hgc, mul_assoc]

/-- Summability of Weil's form (from zeta23's zero-sum summability, applied to `f ⋆ g̃`). -/
lemma summable_Wsummand {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) := by
  have h := (WeilEF.EF_lit_zetaZeroConfig (weilTest f g) (weilTest_contDiff hf hg.continuous hfc)
    (weilTest_hasCompactSupport hfc hgc)).1
  refine h.congr fun ρ => ?_
  rw [Wsummand_eq hf.continuous hg.continuous hfc hgc]

/-- **Explicit formula for `f ⋆ g̃`**: `W(f ⋆ g̃) = Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))`. -/
theorem weilDistribution_weilTest {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    weilDistribution (weilTest f g) = Z.W f g := by
  have h := (WeilEF.EF_lit_zetaZeroConfig (weilTest f g) (weilTest_contDiff hf hg.continuous hfc)
    (weilTest_hasCompactSupport hfc hgc)).2
  rw [weilDistribution, ← h, ZeroConfig.W]
  exact tsum_congr fun ρ => (Wsummand_eq hf.continuous hg.continuous hfc hgc ρ).symm

/-- **Explicit formula for `f ⋆ f̃`**: `W(f ⋆ f̃) = Σ_ρ m_ρ h_f(γ_ρ) conj(h_f(conj γ_ρ))`. -/
theorem weilDistribution_weilSquare {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    weilDistribution (weilSquare f) = Z.W f f :=
  weilDistribution_weilTest hf hf hfc hfc

/-- On the critical line `γ_ρ` is real. -/
lemma conj_gammaOf_of_re {ρ : ℂ} (h : ρ.re = 1 / 2) : conj (gammaOf ρ) = gammaOf ρ := by
  rw [Complex.conj_eq_iff_im]
  simp [gammaOf, h]

/-- Under RH every nontrivial zero has real part `1/2`. -/
lemma re_eq_half_of_RH (hRH : RiemannHypothesis) (ρ : Z.carrier) : (ρ : ℂ).re = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := ρ.2
  refine hRH _ h0 ?_ ?_
  · rintro ⟨k, hk⟩
    rw [hk] at h1
    simp at h1
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  · intro h; rw [h, Complex.one_re] at h2; exact lt_irrefl _ h2

/-- **RH ⇒ Weil positivity** (Weil 1952): under RH, `W(f ⋆ f̃) = Σ_ρ m_ρ |h_f(γ_ρ)|²` is real and `≥ 0` for every
`f ∈ C²_c(ℝ)`. -/
theorem weilDistribution_weilSquare_nonneg (hRH : RiemannHypothesis) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    0 ≤ weilDistribution (weilSquare f) := by
  rw [weilDistribution_weilSquare hf hfc, ZeroConfig.W]
  have hterm : ∀ ρ : Z.carrier, Z.Wsummand f f ρ
      = (((Z.mult ρ : ℝ) * Complex.normSq (paperFT f (gammaOf ρ)) : ℝ) : ℂ) := by
    intro ρ
    rw [ZeroConfig.Wsummand, conj_gammaOf_of_re (re_eq_half_of_RH hRH ρ), mul_assoc,
      Complex.mul_conj]
    push_cast
    ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.zero_le_real.2 (tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))

end LeanClassics.Weil
