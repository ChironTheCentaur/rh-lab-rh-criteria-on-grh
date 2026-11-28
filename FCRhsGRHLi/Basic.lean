/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/fc_rhs_grh/FCRhsGRHLi/Basic.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
The formal-conjectures statements and definitions in this file are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannHypothesisEquivalents.lean at commit 9097e2f9
(Copyright The Formal Conjectures Authors, Apache License, Version 2.0); the pinned file is in controls/fc_pin/.
-/
import LeanClassics.FCLi
import LeanClassics.FCNyman
import LeanClassics.FCWeil
import Main

/-!
# formal-conjectures' five `_rhs` statements, RESTING ON GRH (label RESTS_ON_GRH, see rh/RESTS_ON_GRH.md)

formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (pin 9097e2f9) states each RH criterion
twice: as `RiemannHypothesis ↔ X` and as `X` alone (`*_criterion_rhs`). The `↔` forms are proved here with no
hypothesis (`robin_criterion`, `lagarias_criterion` in `../fc_robin_lagarias`; `li_criterion`,
`beurling_nyman_criterion`, `weil_positivity_criterion` in `../lean_classics`). Each `X` alone is equivalent to RH, so
it can only be had by applying the `↔` form to a proof of RH. Below it is applied to
`riemannHypothesis : RiemannHypothesis` from lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207
(grh-compact, module `Main`), the external proof that `../rests_on_grh` uses.

So nothing here is "unconditional": every theorem is true if grh-lean's proof is right, and `#print axioms`
(AxiomAuditRobin.lean, AxiomAuditLi.lean) covers both our proof and grh-lean's. The proof of `riemannHypothesis` is not reviewed by this
project (replay record in `../rests_on_grh/README.md`).

The five statements are FC's text verbatim, under FC's own opens (`scripts/fc_verbatim_check_rhs.py`).

Two libraries, never imported together: Robin1984's PNT+ copy and LeanClassics' `Zeta23.FromPNTPlus.Rectangle` both
declare the root-level `RectangleBorder`, so `robin_criterion` / `lagarias_criterion` (Robin1984) and `li_criterion` /
`beurling_nyman_criterion` / `weil_positivity_criterion` (Zeta23) cannot share an environment. This file: Li, Beurling-Nyman and Weil.
-/

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens_rhs_li
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

namespace RiemannHypothesis

-- FC-VERBATIM-BEGIN rhs_li
theorem li_criterion_rhs {n : ℕ} (hn : 0 < n) : 0 < lambda n := by
-- FC-VERBATIM-END
  exact li_criterion.1 _root_.riemannHypothesis n hn

-- FC-VERBATIM-BEGIN rhs_beurling_nyman
theorem beurling_nyman_criterion_rhs :
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := by
-- FC-VERBATIM-END
  exact beurling_nyman_criterion.1 _root_.riemannHypothesis

-- FC-VERBATIM-BEGIN rhs_weil_positivity
theorem weil_positivity_criterion_rhs {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g)
    (h : IsTestFunction g) :
    weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
-- FC-VERBATIM-END
  exact weil_positivity_criterion.1 _root_.riemannHypothesis g hg h

end RiemannHypothesis

end LeanClassics.FCRH
