/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/FCRHDefs.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
The formal-conjectures statements and definitions in this file are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannHypothesisEquivalents.lean at commit 9097e2f9
(Copyright The Formal Conjectures Authors, Apache License, Version 2.0); the pinned file is in controls/fc_pin/.
-/
import Mathlib

/-!
# formal-conjectures' RH criteria (Li, Beurling-Nyman, Weil): definitions, copied verbatim

The blocks between `FC-VERBATIM-BEGIN` and `FC-VERBATIM-END` are copied from google-deepmind/formal-conjectures
`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(pinned copy: `fc_pin/RiemannHypothesisEquivalents@9097e2f9.lean`, Apache-2.0, The Formal Conjectures Authors),
with only the `@[category ...]` attribute lines removed (that attribute lives in FC's util package).
`scripts/fc_verbatim_check.py` re-checks every block, and the theorem statements in `FCLi` / `FCNyman` / `FCWeil`,
against the pinned file.

`RiemannHypothesis` below is Mathlib's, the same constant FC uses.
-/

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

namespace RiemannHypothesis

-- FC-VERBATIM-BEGIN li_defs
/-- The nontrivial zeros of the Riemann zeta function with positive imaginary part. Since the
nontrivial zeros are closed under complex conjugation, these determine all nontrivial zeros. -/
def nontrivialPosZeros : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0}

/-- The numbers
$$
  \lambda_n := \sum_{\rho}\left(1 - \left(1 - \frac{1}{\rho}\right)^n\right)
$$
appearing in Li's criterion, summing over the nontrivial zeros $\rho$ of the
Riemann zeta function.

This is a real number because nontrivial zeros always come in conjugate pairs.
Note that, as stated, the sum is only conditionally convergent, however it is absolutely convergent
when taken in conjugate pairs, since $1/\rho + 1/\bar\rho = 2\Re\rho/|\rho|^2$. Hence we sum
over the zeros with positive imaginary part with summand `2 * (_).re`, which makes the unordered
sum `∑'` meaningful. -/
noncomputable def lambda (n : ℕ) : ℝ := ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re
-- FC-VERBATIM-END

-- FC-VERBATIM-BEGIN nyman_defs
/-- The function $\rho_{\theta} := \left\{\frac{\theta}{x}\right\}$ appearing in the
Beurling-Nyman criterion. -/
noncomputable def fractScalarInv (θ : ℝ) (x : ℝ) : ℝ := Int.fract (θ / x)

theorem aEStronglyMeasurable_fractScalarInv (θ : ℝ) : AEStronglyMeasurable (fractScalarInv θ) :=
  (measurable_fract.comp (measurable_const.div measurable_id)).aestronglyMeasurable

theorem fractScalarInv_memLp2 (θ : ℝ) :
    MemLp (fractScalarInv θ) 2 (volume.restrict (Set.Ioc 0 1)) :=
  .of_bound (aEStronglyMeasurable_fractScalarInv θ).restrict 1 <|
    Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le

/-- The linear combination $\sum_{\nu = 1}^n c_{\nu}\rho_{\theta_\nu}$ expressed explicitly as an
element of $L^2(0, 1)$. -/
noncomputable def fractScalarInvSumL2 (n : ℕ) (c θ : Fin n → ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ∑ ν, c ν • (fractScalarInv_memLp2 (θ ν)).toLp _
-- FC-VERBATIM-END

-- FC-VERBATIM-BEGIN weil_defs
/-- The additive Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilArchimedean (f : ℝ → ℝ) : ℝ :=
  ((4 * π).log + eulerMascheroniConstant) * f 0 +
    ∫ x in Set.Ioi 0, (f x + f (-x) - 2 * exp (-x / 2) * f 0) * exp (x / 2) / (exp x - exp (-x))

/-- The additive non-Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilNonArchimedean (p : ℕ) (f : ℝ → ℝ) : ℝ :=
    log p * ∑' m : ℕ, exp (-(m + 1) * log p / 2) * (f ((m + 1) * log p) + f (-(m + 1) * log p))

/-- The additive condition on test functions. The property in [Co26] that $\hat{g}(\pm i/2) = 0$,
where $\hat{g}$ is the Mellin transform, corresponds to the vanishing of the Fourier transform
at $\pm 1/2$. -/
def IsTestFunction (g : ℝ → ℝ) : Prop := ∫ x, g x * exp (x / 2) = 0 ∧ ∫ x, g x * exp (-x / 2) = 0
-- FC-VERBATIM-END

end RiemannHypothesis

end LeanClassics.FCRH
