/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HadamardProduct.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Hadamard's product for ξ (Davenport, Multiplicative Number Theory, ch. 12, (5)):

  ξ(s) = ξ(0) · e^{Bs} · ∏_ρ (1 − s/ρ) e^{s/ρ},   ξ(0) = 1/2,  B = −(1 + γ/2 − ½ log 4π),

the product over the nontrivial zeros ρ of ζ repeated according to multiplicity, converging for every s.
Here ξ s = s(s−1)/2·Λ₀(s) + 1/2 (`LeanClassics.Lagarias.ξ`).

Proof: |(1 − z)e^z − 1| ≤ 3|z|² for |z| ≤ 1 and ∑ m_ρ/|ρ|² < ∞ give a locally uniformly convergent
product P, entire. Off the zeros its logarithmic derivative is ∑ m_ρ(1/(s − ρ) + 1/ρ), which by Hadamard's
partial fractions (`hasSum_logDeriv_ξ`) is ξ′/ξ(s) + (1 + γ/2 − ½ log 4π), the logarithmic derivative of
Q(s) = 2ξ(s)e^{(1 + γ/2 − ½ log 4π)s}. So P/Q is constant on the connected set {ξ ≠ 0}, equal to 1 at
s = 0, and P = Q on that dense set, hence everywhere.
-/
import LeanClassics.Hadamard
import LeanClassics.NormSqCriterion

open Complex Filter Topology

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- Zeros repeated according to multiplicity. -/
abbrev Z : Type := Σ ρ : C, Fin (zeroMult (ρ : ℂ))

/-- The Weierstrass factor (1 − s/ρ) e^{s/ρ}. -/
def fac (k : Z) (s : ℂ) : ℂ := (1 - s / (k.1 : ℂ)) * cexp (s / (k.1 : ℂ))

lemma norm_E_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(1 - z) * cexp z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have e : (1 - z) * cexp z - 1 = (cexp z - 1 - z) - z * (cexp z - 1) := by ring
  rw [e]
  have h1 := norm_exp_sub_one_sub_id_le hz
  have h2 := norm_exp_sub_one_le hz
  calc ‖(cexp z - 1 - z) - z * (cexp z - 1)‖ ≤ ‖cexp z - 1 - z‖ + ‖z‖ * ‖cexp z - 1‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * ‖z‖) := by gcongr
    _ = 3 * ‖z‖ ^ 2 := by ring

lemma summable_mult_div_normSq_carrier :
    Summable (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ)) :=
  hasSum_mult_div_normSq.summable

lemma summable_inv_normSq_Z : Summable (fun k : Z => 1 / Complex.normSq (k.1 : ℂ)) := by
  rw [summable_sigma_of_nonneg (fun k => div_nonneg zero_le_one (Complex.normSq_nonneg _))]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  convert summable_mult_div_normSq_carrier using 1
  funext ρ
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma finite_small (R : ℝ) : {k : Z | ‖(k.1 : ℂ)‖ < R}.Finite := by
  have hS : {ρ : C | ‖(ρ : ℂ)‖ < R}.Finite := by
    have hw := zetaZeroConfig.finite_window (-R) R
    refine (hw.preimage Subtype.val_injective.injOn).subset ?_
    intro ρ hρ
    have hρ' : ‖(ρ : ℂ)‖ < R := hρ
    have him := Complex.abs_im_le_norm (ρ : ℂ)
    refine ⟨ρ.2, ?_, ?_⟩ <;> [linarith [neg_abs_le (ρ : ℂ).im]; linarith [le_abs_self (ρ : ℂ).im]]
  refine (hS.preimage' fun ρ _ => ?_).subset (fun k hk => hk)
  exact (Set.finite_range (Sigma.mk (β := fun ρ : C => Fin (zeroMult (ρ : ℂ))) ρ)).subset
    (fun k hk => by
      obtain ⟨ρ', j⟩ := k
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨j, rfl⟩)

lemma eventually_bound (R : ℝ) : ∀ᶠ k : Z in cofinite, ∀ s : ℂ, ‖s‖ ≤ R →
    ‖fac k s - 1‖ ≤ 3 * max R 1 ^ 2 * (1 / Complex.normSq (k.1 : ℂ)) := by
  filter_upwards [(finite_small (max R 1)).compl_mem_cofinite] with k hk s hs
  have hk' : max R 1 ≤ ‖(k.1 : ℂ)‖ := not_lt.mp hk
  have hρ : 0 < ‖(k.1 : ℂ)‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hk')
  have hz : ‖s / (k.1 : ℂ)‖ ≤ 1 := by
    rw [norm_div, div_le_one hρ]; linarith [le_max_left R 1]
  have := norm_E_sub_one_le hz
  unfold fac
  refine this.trans ?_
  rw [norm_div, div_pow, Complex.normSq_eq_norm_sq, mul_one_div, mul_div_assoc]
  gcongr
  linarith [le_max_left R 1]

lemma continuous_fac (k : Z) : Continuous (fac k) := by unfold fac; fun_prop

lemma hasProdLocUnif : HasProdLocallyUniformlyOn fac (fun s => ∏' k, fac k s) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ (fun K _ hK => ?_)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h := Summable.hasProdUniformlyOn_one_add (f := fun k s => fac k s - 1) hK
    (summable_inv_normSq_Z.mul_left (3 * max R 1 ^ 2))
    (by filter_upwards [eventually_bound R] with k hk s hs using hk s (hR s hs))
    (fun k => ((continuous_fac k).sub continuous_const).continuousOn)
  simpa using h

/-- The Hadamard product P(s) = ∏_ρ (1 − s/ρ) e^{s/ρ}. -/
def P (s : ℂ) : ℂ := ∏' k, fac k s

lemma hasProd_P (s : ℂ) : HasProd (fun k => fac k s) (P s) := hasProdLocUnif.hasProd (Set.mem_univ s)

lemma differentiable_P : Differentiable ℂ P := by
  have := hasProdLocUnif.differentiableOn
    (.of_forall fun t => by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun k _ => (by unfold fac; fun_prop :
        DifferentiableOn ℂ (fac k) Set.univ))) isOpen_univ
  exact fun s => (this s (Set.mem_univ s)).differentiableAt Filter.univ_mem

lemma summable_norm_fac_sub_one (s : ℂ) : Summable (fun k : Z => ‖fac k s - 1‖) :=
  (summable_inv_normSq_Z.mul_left (3 * max ‖s‖ 1 ^ 2)).of_norm_bounded_eventually
    (by filter_upwards [eventually_bound ‖s‖] with k hk; rw [norm_norm]; exact hk s le_rfl)

lemma carrier_ne_zero (ρ : C) : (ρ : ℂ) ≠ 0 := by
  intro h
  have : 0 < (ρ : ℂ).re := ρ.2.2.1
  rw [h, Complex.zero_re] at this; exact lt_irrefl _ this

lemma ne_of_xi_ne_zero {s : ℂ} (h : xi s ≠ 0) (ρ : C) : s ≠ ρ := by
  intro e; exact (xi_ne_zero_iff_not_mem s).mp h (e ▸ ρ.2)

lemma fac_ne_zero {s : ℂ} (h : xi s ≠ 0) (k : Z) : fac k s ≠ 0 := by
  have hρ := carrier_ne_zero k.1
  have hs := ne_of_xi_ne_zero h k.1
  unfold fac
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro e
  apply hs
  field_simp at e
  linear_combination -e

lemma logDeriv_fac {s : ℂ} (h : xi s ≠ 0) (k : Z) :
    logDeriv (fac k) s = 1 / (s - k.1) + 1 / (k.1 : ℂ) := by
  have hρ := carrier_ne_zero k.1
  have hs : s - k.1 ≠ 0 := sub_ne_zero.mpr (ne_of_xi_ne_zero h k.1)
  have hd0 := (hasDerivAt_id s).div_const (k.1 : ℂ)
  have hd : HasDerivAt (fac k)
      ((0 - 1 / (k.1 : ℂ)) * cexp (s / k.1) + (1 - s / k.1) * (cexp (s / k.1) * (1 / k.1))) s :=
    ((hasDerivAt_const s (1 : ℂ)).sub hd0).mul hd0.cexp
  rw [logDeriv_apply, hd.deriv]
  unfold fac
  have he := Complex.exp_ne_zero (s / (k.1 : ℂ))
  have h1 : (1 - s / (k.1 : ℂ)) ≠ 0 := by
    have := fac_ne_zero h k; unfold fac at this; exact left_ne_zero_of_mul this
  have hs' : (k.1 : ℂ) - s ≠ 0 := fun e => hs (by linear_combination -e)
  field_simp
  ring

lemma summable_logDeriv_fac {s : ℂ} (h : xi s ≠ 0) :
    Summable (fun k : Z => 1 / (s - k.1) + 1 / (k.1 : ℂ)) := by
  refine Summable.of_norm ?_
  rw [summable_sigma_of_nonneg (fun k => norm_nonneg _)]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  refine (summable_norm_hadamard h : Summable fun ρ : C =>
    ‖(zeroMult (ρ : ℂ) : ℂ) * (1 / (s - ρ) + 1 / (ρ : ℂ))‖).congr fun ρ => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast]
  rfl

lemma P_ne_zero {s : ℂ} (h : xi s ≠ 0) : P s ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun k : Z => fac k s - 1)
    (fun k => by simpa using fac_ne_zero h k) (summable_norm_fac_sub_one s)
  simpa [P] using this

lemma logDeriv_P {s : ℂ} (h : xi s ≠ 0) : logDeriv P s = logDeriv xi s + dav := by
  have hU : s ∈ {s : ℂ | xi s ≠ 0} := h
  have hm : MultipliableLocallyUniformlyOn fac {s : ℂ | xi s ≠ 0} :=
    ⟨_, TendstoLocallyUniformlyOn.mono hasProdLocUnif (Set.subset_univ _)⟩
  have := logDeriv_tprod_eq_tsum isOpen_U hU (fun k => fac_ne_zero h k)
    (fun k => (by unfold fac; fun_prop : Differentiable ℂ (fac k)).differentiableOn)
    ((summable_logDeriv_fac h).congr fun k => (logDeriv_fac h k).symm) hm (P_ne_zero h)
  have hP : (fun x => ∏' k, fac k x) = P := rfl
  rw [hP] at this
  rw [this, tsum_congr (logDeriv_fac h), (summable_logDeriv_fac h).tsum_sigma,
    logDeriv_xi_add_dav h, G]
  refine tsum_congr fun ρ => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hterm]

/-- Q(s) = 2 ξ(s) e^{(1 + γ/2 − ½ log 4π) s}. -/
def Q (s : ℂ) : ℂ := 2 * xi s * cexp (dav * s)

lemma hasDerivAt_Q (s : ℂ) :
    HasDerivAt Q (2 * deriv xi s * cexp (dav * s) + 2 * xi s * (cexp (dav * s) * dav)) s := by
  have h1 := ((xi_differentiable s).hasDerivAt).const_mul (2 : ℂ)
  have h2 := (((hasDerivAt_id s).const_mul (dav : ℂ)).cexp)
  have := h1.mul h2
  simp only [id, mul_one] at this
  exact this

lemma differentiable_Q : Differentiable ℂ Q := fun s => (hasDerivAt_Q s).differentiableAt

lemma logDeriv_Q {s : ℂ} (h : xi s ≠ 0) : logDeriv Q s = logDeriv xi s + dav := by
  rw [logDeriv_apply, (hasDerivAt_Q s).deriv, logDeriv_apply, Q]
  have he := Complex.exp_ne_zero ((dav : ℂ) * s)
  field_simp

lemma Q_ne_zero {s : ℂ} (h : xi s ≠ 0) : Q s ≠ 0 := by
  unfold Q; exact mul_ne_zero (mul_ne_zero two_ne_zero h) (Complex.exp_ne_zero _)

lemma P_eq_Q_of_ne {s : ℂ} (h : xi s ≠ 0) : P s = Q s := by
  set U := {s : ℂ | xi s ≠ 0}
  have hdiff : DifferentiableOn ℂ (P / Q) U := fun z hz =>
    (differentiable_P z |>.div (differentiable_Q z) (Q_ne_zero hz)).differentiableWithinAt
  have hder : U.EqOn (deriv (P / Q)) 0 := by
    intro z hz
    have hz' : xi z ≠ 0 := hz
    rw [deriv_div (differentiable_P z) (differentiable_Q z) (Q_ne_zero hz'), Pi.zero_apply]
    have hP := logDeriv_P hz'
    have hQ := logDeriv_Q hz'
    rw [logDeriv_apply] at hP hQ
    have hP0 := P_ne_zero hz'
    have hQ0 := Q_ne_zero hz'
    have e1 : deriv P z = (logDeriv xi z + dav) * P z := by rw [← hP]; field_simp
    have e2 : deriv Q z = (logDeriv xi z + dav) * Q z := by rw [← hQ]; field_simp
    rw [e1, e2]; ring
  have h0 : (0 : ℂ) ∈ U := by show xi 0 ≠ 0; simp [xi]
  have hc := isOpen_U.is_const_of_deriv_eq_zero isConnected_U.isPreconnected hdiff hder h h0
  have hP0 : P 0 = 1 := by simp [P, fac]
  have hQ0 : Q 0 = 1 := by simp [Q, xi]
  rw [Pi.div_apply, Pi.div_apply, hP0, hQ0, div_one] at hc
  rwa [div_eq_one_iff_eq (Q_ne_zero h)] at hc

lemma P_eq_Q : P = Q := by
  have hd : Dense {s : ℂ | xi s ≠ 0} := by
    have : {s : ℂ | xi s ≠ 0} = (C : Set ℂ)ᶜ := by
      ext s; exact xi_ne_zero_iff_not_mem s
    rw [this]; exact carrier_countable.dense_compl ℝ
  exact differentiable_P.continuous.ext_on hd differentiable_Q.continuous fun s hs => P_eq_Q_of_ne hs

/-- **Hadamard's product for ξ** (Davenport ch. 12 (5)): for every s ∈ ℂ,
  ∏_ρ (1 − s/ρ) e^{s/ρ} = 2 ξ(s) e^{(1 + γ/2 − ½ log 4π) s},
the product over the zeros of ζ in the open critical strip, each repeated (analyticOrderAt ζ ρ) times.
Equivalently ξ(s) = ξ(0) e^{Bs} ∏_ρ (1 − s/ρ) e^{s/ρ} with ξ(0) = 1/2 and B = −(1 + γ/2 − ½ log 4π). -/
theorem hasProd_xi (s : ℂ) :
    HasProd (fun k : Σ ρ : StripZero, Fin (analyticOrderAt riemannZeta ρ.1).toNat =>
        (1 - s / k.1.1) * cexp (s / k.1.1))
      (2 * Lagarias.ξ s *
        cexp (((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ) * s)) := by
  have := hasProd_P s
  rw [P_eq_Q] at this
  exact this

/-- The Hadamard product converges absolutely: ∑_ρ m_ρ |(1 − s/ρ) e^{s/ρ} − 1| < ∞. -/
theorem summable_norm_hadamard_factor_sub_one (s : ℂ) :
    Summable (fun k : Σ ρ : StripZero, Fin (analyticOrderAt riemannZeta ρ.1).toNat =>
        ‖(1 - s / k.1.1) * cexp (s / k.1.1) - 1‖) :=
  summable_norm_fac_sub_one s

end LeanClassics.ZeroSum
