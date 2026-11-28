import FCRhsGRHLi
-- Control for FCRhsGRHLi (formal-conjectures' li_criterion_rhs, beurling_nyman_criterion_rhs,
-- weil_positivity_criterion_rhs): every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_fc_rhs_li.sh, a set comparison); the rest MUST NOT.
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
open LeanClassics.FCRH.RiemannHypothesis

-- 1. Li at n = 0 (lambda 0 = 0)
example : 0 < lambda 0 := li_criterion_rhs (n := 0) (by norm_num)
-- 2. Li's criterion applied to False instead of RH
example (h : False) {n : ℕ} (hn : 0 < n) : 0 < lambda n := li_criterion.1 h n hn
-- 3. Weil with ≥ in place of ≤
example {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g) (h : IsTestFunction g) : weilArchimedean (g ⋆ fun x ↦ g (-x)) + ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≥ 0 := weil_positivity_criterion_rhs hg h
-- 4. Beurling-Nyman with θ in the open interval (a different set)
example : Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ) (hθ : ∀ ν, θ ν ∈ Set.Ioo 0 1) (h : ∑ ν, c ν * θ ν = 0) } := beurling_nyman_criterion_rhs
-- 5. Beurling-Nyman without RH: the iff alone is not the density statement
example : Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ) (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := beurling_nyman_criterion

-- Positive controls: the true statements retyped, and RH itself back from each _rhs form
example {n : ℕ} (hn : 0 < n) : 0 < lambda n := li_criterion_rhs hn
example : RiemannHypothesis := li_criterion.2 fun _ hn => li_criterion_rhs hn
example : RiemannHypothesis := beurling_nyman_criterion.2 beurling_nyman_criterion_rhs
example : RiemannHypothesis := weil_positivity_criterion.2 fun _ hg h => weil_positivity_criterion_rhs hg h
