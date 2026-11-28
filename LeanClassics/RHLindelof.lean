/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RHLindelof.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1.
-/
/-
Littlewood (1912): the Riemann hypothesis implies the Lindelöf hypothesis,
|ζ(1/2 + it)| ≪_ε |t|^ε.

Proof. Under RH, B(z) = ζ(2 + it + z) has no zeros on |z| ≤ 3/2 − δ/4 (for t ≥ 6), so it has a
holomorphic logarithm J with J(0) = 0 and Re J = log|B| − log|B(0)| (zeta23/PNT+'s
`LogOfAnalyticFunction`). Since |ζ(2 + it)| ≥ 1/3 and |ζ| ≤ K t on Re s ≥ 1/2, Borel–Carathéodory
gives |J| ≪ log t / δ on |z| = 3/2 − δ, and |J| ≪ 1 on |z| = 1/2 (applied on |z| < 3/4, where
Re s > 5/4). Hadamard's three
circles (from Mathlib's three-lines theorem via z = e^w) gives |J| ≪ (log t)^θ, θ < 1, on
|z| = 3/2 − 2δ, so |ζ(1/2 + 2δ + it)| ≪_ε t^ε. Phragmén–Lindelöf on the strip 0 ≤ Re s ≤ 1/2 + 2δ,
with |ζ(it)| ≪ |t|^{1/2} log|t| on the left (the functional equation, `Lindelof`), then gives
|ζ(1/2 + it)| ≪ |t|^{2δ + ε} log|t|.
-/
import LeanClassics.Lindelof
import Zeta23.FromPNTPlus.StrongPNTPrefix

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.RHLindelof

/-! ### Zeros and bounds -/

lemma zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have := hRH s hz (by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; positivity
    linarith) h1
  linarith

lemma norm_one_div_cpow (n : ℕ) (s : ℂ) :
    ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ s.re := by
  rw [norm_div, norm_one, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  push_cast; ring

lemma summable_one_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
  have h := (Real.summable_one_div_nat_rpow.mpr hσ)
  have := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using this

/-- `|ζ(s)| ≤ ∑ (n+1)^{−σ₀}` for `Re s ≥ σ₀ > 1`. -/
lemma norm_zeta_le_of_re {σ₀ : ℝ} (hσ₀ : 1 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ₀ := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum := summable_one_div_rpow hσ₀
  have hle : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n : ℝ) + 1) ^ σ₀ := fun n => by
    rw [norm_one_div_cpow]
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hsum

/-- `|ζ(s) − 1| ≤ π²/6 − 1` for `Re s ≥ 2`. -/
lemma norm_zeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  have hsum2 := summable_one_div_rpow (σ := 2) (by norm_num)
  have hle : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := fun n => by
    rw [norm_one_div_cpow]
    gcongr
    · exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hsC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (hsum2.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsC.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hle' : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ s‖ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
    fun n => hle (n + 1)
  have hsum2' := (summable_nat_add_iff 1).mpr hsum2
  refine (norm_tsum_le_tsum_norm ((hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle'))).trans ?_
  refine (Summable.tsum_le_tsum hle' (hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle') hsum2').trans ?_
  -- ∑_{n ≥ 0} 1/(n+2)^2 = π²/6 − 1
  have hz := hasSum_zeta_two
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hz
    simpa using this
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_add, one_pow, div_one] at h2
  refine le_of_eq ?_
  rw [← h2.tsum_eq]
  refine tsum_congr fun n => ?_
  push_cast
  rw [Real.rpow_two]

lemma norm_zeta_ge {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  have h := norm_zeta_sub_one_le hs
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have := norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_one, sub_sub_cancel] at this
  have h' : ‖1 - riemannZeta s‖ = ‖riemannZeta s - 1‖ := norm_sub_rev _ _
  linarith

/-- |ζ(s)| ≤ K |Im s| for Re s ≥ 1/2 and |Im s| ≥ 4. -/
lemma norm_zeta_le_lin : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ K * |s.im| := by
  obtain ⟨A, hA, C, hC, hbnd⟩ := ZetaUpperBnd
  refine ⟨max 5 C, le_trans (by norm_num) (le_max_left _ _), fun s h0 ht => ?_⟩
  have hK5 : (5 : ℝ) ≤ max 5 C := le_max_left _ _
  have hKC : C ≤ max 5 C := le_max_right _ _
  rcases le_or_gt s.re 1 with h1 | h1
  · have := Lindelof.norm_zeta_le_right h0 h1 (by linarith)
    nlinarith
  rcases le_or_gt s.re 2 with h2 | h2
  · have hs : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
    have hl : 0 < Real.log |s.im| := Real.log_pos (by linarith)
    have := hbnd s.re s.im (by linarith) ⟨by
      have : 0 < A / Real.log |s.im| := div_pos hA.1 hl
      linarith, h2⟩
    rw [hs] at this
    have hlog : Real.log |s.im| ≤ |s.im| :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact this.trans (mul_le_mul hKC hlog hl.le (by linarith))
  · have h := norm_zeta_sub_one_le h2.le
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 := norm_le_norm_sub_add (riemannZeta s) 1
    rw [norm_one] at h3
    nlinarith

/-! ### Borel–Carathéodory and Hadamard's three circles -/

lemma bc_bound {J : ℂ → ℂ} {R M r : ℝ} (hM : 0 < M) (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) R, (J z).re ≤ M) (h0 : J 0 = 0) (hr0 : 0 ≤ r) (hr : r < R)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖J z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := by linarith
  have hzb : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine (Complex.borelCaratheodory_zero hM hJ (fun w hw => hre w hw) hR hzb h0).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hz)]

/-- Hadamard's three circles theorem, from Mathlib's three lines theorem via z = e^w. -/
lemma three_circles {J : ℂ → ℂ} {R r₁ r₂ r₃ a b : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (h13 : r₁ < r₃) (h3R : r₃ < R) (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (ha : ∀ z : ℂ, ‖z‖ = r₁ → ‖J z‖ ≤ a) (hb : ∀ z : ℂ, ‖z‖ = r₃ → ‖J z‖ ≤ b)
    {z : ℂ} (hz : ‖z‖ = r₂) :
    ‖J z‖ ≤ a ^ (1 - (Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      b ^ ((Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  set g : ℂ → ℂ := fun w => J (Complex.exp w) with hg
  have hlu : Real.log r₁ < Real.log r₃ := Real.log_lt_log h1 h13
  have hexp : ∀ w : ℂ, ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp
  have hdiff : ∀ w : ℂ, w.re ≤ Real.log r₃ → DifferentiableAt ℂ g w := by
    intro w hw
    have hmem : Complex.exp w ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hexp]
      calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw
        _ = r₃ := Real.exp_log (by linarith)
        _ < R := h3R
    exact (hJ.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp w
      Complex.differentiableAt_exp
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DiffContOnCl ℂ g
      (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) :=
    ⟨fun w hw => (hdiff w (le_of_lt hw.2)).differentiableWithinAt,
     fun w hw => (hdiff w (hcl hw).2).continuousAt.continuousWithinAt⟩
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) r₃).exists_bound_of_continuousOn
    (hJ.continuousOn.mono (Metric.closedBall_subset_ball h3R))
  have hB : BddAbove ((norm ∘ g) ''
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃)) := by
    refine ⟨Mb, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwm : Complex.exp w ∈ Metric.closedBall (0 : ℂ) r₃ := by
      rw [mem_closedBall_zero_iff, hexp]
      calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw.2
        _ = r₃ := Real.exp_log (by linarith)
    exact hMb _ hwm
  have hlz : Complex.log z ∈
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
    show (Complex.log z).re ∈ Set.Icc _ _
    rw [Complex.log_re, hz]
    exact ⟨Real.log_le_log h1 h12, Real.log_le_log (by linarith) h23⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (a := a) (b := b) hlu hlz hd hB
    (fun w hw => by
      have hw' : w.re = Real.log r₁ := hw
      apply ha
      rw [hexp, hw', Real.exp_log h1])
    (fun w hw => by
      have hw' : w.re = Real.log r₃ := hw
      apply hb
      rw [hexp, hw', Real.exp_log (by linarith)])
  simp only [g, Complex.exp_log hz0, Complex.log_re, hz] at key
  exact key

/-! ### The bound on the line Re s = 1/2 + 2δ -/

/-- Z(σ) = ∑ (n+1)^{−σ} = ζ(σ). -/
def Z (σ : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ

lemma Z_nonneg (σ : ℝ) : 0 ≤ Z σ := tsum_nonneg fun n => by positivity

/-- The three-circles exponent for the radii 1/2 < 3/2 − 2δ < 3/2 − δ. -/
def theta (δ : ℝ) : ℝ :=
  (Real.log (3 / 2 - 2 * δ) - Real.log (1 / 2)) / (Real.log (3 / 2 - δ) - Real.log (1 / 2))

lemma theta_nonneg {δ : ℝ} (hδ : δ ≤ 1 / 4) : 0 ≤ theta δ := by
  unfold theta
  apply div_nonneg
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (show (1 : ℝ) / 2 ≤ 3 / 2 - 2 * δ by linarith)]
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (show (1 : ℝ) / 2 ≤ 3 / 2 - δ by linarith)]

lemma theta_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) : theta δ < 1 := by
  unfold theta
  have h1 : Real.log (1 / 2) < Real.log (3 / 2 - δ) := Real.log_lt_log (by norm_num) (by linarith)
  have h2 : Real.log (3 / 2 - 2 * δ) < Real.log (3 / 2 - δ) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [div_lt_one (by linarith)]; linarith

/-- Under RH, for t ≥ 6: |ζ(1/2 + 2δ + it)| ≤ 2 exp((4M₁)^{1−θ} (6 log(6Kt)/δ)^θ), and
|ζ(1/2 + 2δ + it)|⁻¹ ≤ 3 exp(the same). -/
lemma log_bound_on_line (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) :
    ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤
      2 * Real.exp ((4 * Real.log (3 * (Z (5 / 4) + 1))) ^ (1 - theta δ) *
        (6 * Real.log (6 * K * t) / δ) ^ (theta δ)) ∧
    ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖⁻¹ ≤
      3 * Real.exp ((4 * Real.log (3 * (Z (5 / 4) + 1))) ^ (1 - theta δ) *
        (6 * Real.log (6 * K * t) / δ) ^ (theta δ)) := by
  set c : ℂ := 2 + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta (c + z) with hB
  set R : ℝ := 3 / 2 - δ / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = 2 + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hU : {w : ℂ | c + w ≠ 1} ∈ 𝓝 z :=
      (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
        (hne1 z (by linarith))
    refine DifferentiableOn.analyticAt (s := {w : ℂ | c + w ≠ 1}) (fun w hw => ?_) hU
    exact ((differentiableAt_riemannZeta hw).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine zeta_ne_zero_of_RH hRH ?_ (hne1 z (by linarith))
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1) one_pos (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
  have hB0hi : ‖B 0‖ ≤ 2 := by
    have h1 := norm_zeta_sub_one_le hB0re
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (B 0) 1
    rw [norm_one] at h2
    have : ‖B 0 - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := h1
    linarith
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith [Z_nonneg (5 / 4)])
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 4), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 4 := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Z (5 / 4) + 1)
      (by linarith [Z_nonneg (5 / 4)]) ?_
    exact (norm_zeta_le_of_re (σ₀ := 5 / 4) (s := c + w) (by norm_num)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖J z‖ ≤ 4 * M₁ := by
    intro z hz
    have := bc_bound (J := J) (R := 3 / 4) (r := 1 / 2) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by norm_num) (by norm_num) hz
    have e : 2 * M₁ * (1 / 2) / (3 / 4 - 1 / 2) = 4 * M₁ := by ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (6 * K * t) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by nlinarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2 - δ / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 2 - δ / 2 := mem_ball_zero_iff.mp hw
    have h6 : 6 * K * t = 3 * (2 * K * t) := by ring
    rw [hM₃, h6]
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have hsim : 4 ≤ |(c + w).im| := by rw [him, abs_of_pos (by linarith)]; linarith
    refine (hKb (c + w) (by rw [hre]; linarith [hzre w]) hsim).trans ?_
    rw [him, abs_of_pos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show w.im ≤ t by linarith) (by linarith : (0 : ℝ) ≤ K)]
  have houter : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 - δ → ‖J z‖ ≤ 6 * M₃ / δ := by
    intro z hz
    have := bc_bound (J := J) hM₃pos (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃
      hJ0 (by linarith) (by linarith) hz
    refine this.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ0]
    nlinarith [mul_pos hM₃pos (mul_pos hδ0 hδ0)]
  -- three circles at z = −(3/2 − 2δ)
  set z₂ : ℂ := -(((3 / 2 - 2 * δ : ℝ)) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = 3 / 2 - 2 * δ := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h3c := three_circles (J := J) (R := R) (r₁ := 1 / 2) (r₂ := 3 / 2 - 2 * δ)
    (r₃ := 3 / 2 - δ) (a := 4 * M₁) (b := 6 * M₃ / δ) (by norm_num) (by linarith) (by linarith)
    (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
  have hcz : c + z₂ = ((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hlog : Real.log ‖B z₂‖ ≤ ‖J z₂‖ + Real.log 2 := by
    have h1 := hJre z₂ hz2b
    have h2 : (J z₂).re ≤ ‖J z₂‖ := Complex.re_le_norm _
    have h3 : Real.log ‖B 0‖ ≤ Real.log 2 := Real.log_le_log (by linarith) hB0hi
    linarith
  have hfin : ‖B z₂‖ ≤ 2 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖ = Real.exp (Real.log ‖B z₂‖) := (Real.exp_log hBz2).symm
      _ ≤ Real.exp (‖J z₂‖ + Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hBz2' : B z₂ = riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I) := by
    simp only [hB, hcz]
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  have hfin' : ‖B z₂‖⁻¹ ≤ 3 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖⁻¹ = Real.exp (-Real.log ‖B z₂‖) := by rw [Real.exp_neg, Real.exp_log hBz2]
      _ ≤ Real.exp (‖J z₂‖ + Real.log 3) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  rw [← hBz2']
  exact ⟨hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3c) (by norm_num)),
    hfin'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3c) (by norm_num))⟩

/-- Under RH, for each 0 < δ ≤ 1/4 and ε > 0: |ζ(1/2 + 2δ + it)| ≤ 2 t^ε and
|ζ(1/2 + 2δ + it)|⁻¹ ≤ 3 t^ε for all large t. -/
lemma zeta_line_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 6 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * t ^ ε ∧
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * t ^ ε := by
  obtain ⟨K, hK, hKb⟩ := norm_zeta_le_lin
  have hθ0 : 0 ≤ theta δ := theta_nonneg hδ
  have hθ1 : theta δ < 1 := theta_lt_one hδ0 hδ
  set θ := theta δ with hθ
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith [Z_nonneg (5 / 4)])).le
  set D : ℝ := (4 * M₁) ^ (1 - θ) * (6 / δ) ^ θ * 2 ^ θ with hD
  have hev : ∀ᶠ t : ℝ in atTop, D / ε ≤ Real.log t ^ (1 - θ) :=
    ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  refine ⟨max (max T₁ 6) (6 * K), le_trans (le_max_right _ _) (le_max_left _ _), fun t ht => ?_⟩
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht6 : 6 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htK : 6 * K ≤ t := le_trans (le_max_right _ _) ht
  have hmain := log_bound_on_line hRH hδ0 hδ hK hKb ht6
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hstep : (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ ≤ ε * Real.log t := by
    calc (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ
        ≤ (4 * M₁) ^ (1 - θ) * ((6 / δ) * (2 * Real.log t)) ^ θ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow (by
            have : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
            positivity) ?_ hθ0
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left hL (by positivity)
      _ = D * Real.log t ^ θ := by
          rw [Real.mul_rpow (x := 6 / δ) (by positivity) (by positivity),
            Real.mul_rpow (x := (2 : ℝ)) (by norm_num) hlt.le, hD]
          ring
      _ ≤ (ε * Real.log t ^ (1 - θ)) * Real.log t ^ θ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := hT₁ t htT₁
          rwa [div_le_iff₀ hε, mul_comm] at this
      _ = ε * Real.log t := by
          rw [mul_assoc, ← Real.rpow_add hlt]; simp
  have hX : Real.exp ((4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ) ≤ t ^ ε := by
    calc Real.exp ((4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ)
        ≤ Real.exp (ε * Real.log t) := Real.exp_le_exp.mpr hstep
      _ = t ^ ε := by rw [Real.rpow_def_of_pos (by linarith), mul_comm ε]
  exact ⟨hmain.1.trans (mul_le_mul_of_nonneg_left hX (by norm_num)),
    hmain.2.trans (mul_le_mul_of_nonneg_left hX (by norm_num))⟩

/-- The bound on the whole line Re s = 1/2 + 2δ, for F(s) = (s − 1)ζ(s). -/
lemma F_line_b (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Lindelof.F (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤
        C * (1 + |t|) ^ (1 + ε) * Real.log (|t| + 3) := by
  obtain ⟨T, hT6, hT⟩ := zeta_line_bound hRH hδ0 hδ hε
  set b : ℝ := 1 / 2 + 2 * δ with hb
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (f := fun t : ℝ => Lindelof.F (b + t * I)) (Lindelof.F_continuous.comp (by fun_prop)).continuousOn
  have hC0 : 0 ≤ max Mc 2 := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨max Mc 2, hC0, fun t => ?_⟩
  have hl := Lindelof.log_ge_one (t := t)
  have h1t : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hp : 1 ≤ (1 + |t|) ^ (1 + ε) := Real.one_le_rpow h1t (by linarith)
  rcases le_or_gt |t| T with htT | htT
  · have := hMc t (abs_le.mp htT)
    calc ‖Lindelof.F (b + t * I)‖ ≤ max Mc 2 := this.trans (le_max_left _ _)
      _ = max Mc 2 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have ht0 : 0 < |t| := by linarith
  have hζ : ‖riemannZeta (b + t * I)‖ ≤ 2 * |t| ^ ε := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htT ⊢; exact (hT t htT.le).1
    · rw [abs_of_neg h0] at htT ⊢
      have := (hT (-t) htT.le).1
      have hconj : (starRingEnd ℂ) ((b : ℂ) + ((-t : ℝ) : ℂ) * I) = (b : ℂ) + t * I := by
        apply Complex.ext <;> simp
      rw [← hconj, riemannZeta_conj, Complex.norm_conj]
      exact this
  have hne : (b : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht0; simp at ht0
  rw [Lindelof.F_eq hne, norm_mul]
  have hn1 : ‖(b : ℂ) + t * I - 1‖ ≤ 1 + |t| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : ((b : ℂ) + t * I - 1).re = b - 1 := by simp
    have him : ((b : ℂ) + t * I - 1).im = t := by simp
    rw [hre, him]
    have : |b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hpow : |t| ^ ε ≤ (1 + |t|) ^ ε := Real.rpow_le_rpow ht0.le (by linarith) hε.le
  calc ‖(b : ℂ) + t * I - 1‖ * ‖riemannZeta (b + t * I)‖
      ≤ (1 + |t|) * (2 * (1 + |t|) ^ ε) :=
        mul_le_mul hn1 (hζ.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = 2 * (1 + |t|) ^ (1 + ε) := by rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    _ = 2 * (1 + |t|) ^ (1 + ε) * 1 := by ring
    _ ≤ max Mc 2 * (1 + |t|) ^ (1 + ε) * Real.log (|t| + 3) := by
        gcongr
        exact le_max_right _ _

/-! ### Phragmén–Lindelöf on the strip 0 ≤ Re s ≤ b -/

/-- h(s) = F(s)·e^{(s − it₀)²}·(1+|t₀|)^{−(α − βs)}, generalising `Lindelof.h`. -/
def hg (α β t₀ : ℝ) (s : ℂ) : ℂ :=
  Lindelof.F s * Complex.exp ((s - t₀ * I) ^ 2) *
    Complex.exp (-((α : ℂ) - β * s) * (Real.log (1 + |t₀|) : ℂ))

lemma hg_differentiable (α β t₀ : ℝ) : Differentiable ℂ (hg α β t₀) := by
  unfold hg
  exact (differentiable_riemannZeta₁.mul (by fun_prop)).mul (by fun_prop)

lemma norm_hg (α β t₀ : ℝ) (s : ℂ) :
    ‖hg α β t₀ s‖ = ‖Lindelof.F s‖ * Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) *
      (1 + |t₀|) ^ (-(α - β * s.re)) := by
  unfold hg
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  congr 2
  · simp [sq, Complex.mul_re]
  · rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_im, Complex.sub_im, mul_zero, sub_zero, Complex.mul_im,
      zero_mul, add_zero]
    ring

lemma hg_line_bound {α β σ K t₀ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hK : 0 ≤ K)
    (he0 : 0 ≤ α - β * σ) (he2 : α - β * σ ≤ 2)
    (hF : ‖Lindelof.F (σ + t * I)‖ ≤ K * (1 + |t|) ^ (α - β * σ) * Real.log (|t| + 3)) :
    ‖hg α β t₀ (σ + t * I)‖ ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) := by
  rw [norm_hg]
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  rw [hre, him]
  set e : ℝ := α - β * σ with he
  set a : ℝ := 1 + |t₀| with ha
  set b : ℝ := 1 + |t - t₀| with hb
  set ℓ : ℝ := Real.log (|t₀| + 3) with hℓ
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hℓ1 : 1 ≤ ℓ := Lindelof.log_ge_one
  have htri : |t| ≤ |t₀| + |t - t₀| := by
    calc |t| = |t₀ + (t - t₀)| := by ring_nf
      _ ≤ |t₀| + |t - t₀| := abs_add_le _ _
  have hab : 1 + |t| ≤ a * b := by
    rw [ha, hb]; nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]
  have hpow : (1 + |t|) ^ e ≤ a ^ e * b ^ e := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hab he0
  have hbe : b ^ e ≤ b ^ 2 := by
    calc b ^ e ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 he2
      _ = b ^ 2 := Real.rpow_two b
  have hlog : Real.log (|t| + 3) ≤ ℓ * b := by
    have h1 : |t| + 3 ≤ (|t₀| + 3) * b := by
      rw [hb]; nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]
    have h2 : Real.log (|t| + 3) ≤ ℓ + Real.log b := by
      rw [hℓ, ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have haa : a ^ e * a ^ (-e) = 1 := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hexp : Real.exp (σ ^ 2 - (t - t₀) ^ 2) ≤ Real.exp 1 * Real.exp (-(t - t₀) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hbu : b ^ 3 * Real.exp (-(t - t₀) ^ 2) ≤ Real.exp (9 / 4) := by
    have := Lindelof.bound_aux (u := t - t₀); rwa [← hb] at this
  have hlogt : 0 ≤ Real.log (|t| + 3) := by linarith [Lindelof.log_ge_one (t := t)]
  have hape : 0 ≤ a ^ (-e) := by positivity
  calc ‖Lindelof.F (σ + t * I)‖ * Real.exp (σ ^ 2 - (t - t₀) ^ 2) * a ^ (-e)
      ≤ (K * (a ^ e * b ^ e) * Real.log (|t| + 3)) *
          (Real.exp 1 * Real.exp (-(t - t₀) ^ 2)) * a ^ (-e) := by
        gcongr
        exact hF.trans (by gcongr)
    _ = K * b ^ e * Real.log (|t| + 3) * Real.exp 1 * Real.exp (-(t - t₀) ^ 2) *
          (a ^ e * a ^ (-e)) := by ring
    _ ≤ K * b ^ 2 * (ℓ * b) * Real.exp 1 * Real.exp (-(t - t₀) ^ 2) * 1 := by
        rw [haa]; gcongr
    _ = K * Real.exp 1 * ℓ * (b ^ 3 * Real.exp (-(t - t₀) ^ 2)) := by ring
    _ ≤ K * Real.exp 1 * ℓ * Real.exp (9 / 4) := by gcongr
    _ = K * Real.exp (13 / 4) * ℓ := by
        rw [show (13 / 4 : ℝ) = 1 + 9 / 4 by norm_num, Real.exp_add]; ring

lemma hg_growth {α β b : ℝ} (t₀ : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (he : ∀ σ : ℝ, 0 < σ → σ < b → 0 ≤ α - β * σ) :
    ∃ c < Real.pi / (b - 0), ∃ B,
    hg α β t₀ =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 b)]
      fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  refine ⟨2, ?_, 5, ?_⟩
  · rw [sub_zero, lt_div_iff₀ hb0]; nlinarith [Real.pi_gt_three]
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 b),
      2 ≤ |z.im| :=
    (tendsto_comap.eventually (eventually_ge_atTop 2)).filter_mono inf_le_left
  have h2 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo 0 b),
      z ∈ Complex.re ⁻¹' Ioo 0 b :=
    (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
  filter_upwards [h1, h2] with z hz hU
  obtain ⟨hre0, hreb⟩ := hU
  have hre1 : z.re < 1 := lt_of_lt_of_le hreb hb1
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_hg]
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hz; norm_num at hz
  have hF : ‖Lindelof.F z‖ ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) := by
    rw [Lindelof.F_eq hz1, norm_mul]
    gcongr
    · calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + |z.im| := by
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
          rw [abs_of_neg (by linarith)]; linarith
    · exact Lindelof.norm_zeta_le_strip hre0.le hre1.le hz
  have hE : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (z.im - t₀)]
  have hA : (1 + |t₀|) ^ (-(α - β * z.re)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _))
      (by linarith [he z.re hre0 hreb])
  calc ‖Lindelof.F z‖ * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) * (1 + |t₀|) ^ (-(α - β * z.re))
      ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) * Real.exp 1 * 1 := by
        gcongr
    _ ≤ Real.exp (5 * Real.exp (2 * |z.im|)) := by
        rw [mul_one]; exact Lindelof.growth_aux (abs_nonneg _)

/-- Phragmén–Lindelöf on 0 ≤ Re s ≤ b with the linear exponent α − βσ. -/
lemma F_strip_bound_gen {α β b K : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (he : ∀ σ : ℝ, 0 ≤ σ → σ ≤ b → 0 ≤ α - β * σ ∧ α - β * σ ≤ 2)
    (h0 : ∀ t : ℝ, ‖Lindelof.F (t * I)‖ ≤ K * (1 + |t|) ^ α * Real.log (|t| + 3))
    (hb : ∀ t : ℝ, ‖Lindelof.F (b + t * I)‖ ≤ K * (1 + |t|) ^ (α - β * b) * Real.log (|t| + 3))
    {σ t₀ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ b) :
    ‖Lindelof.F (σ + t₀ * I)‖ ≤
      K * Real.exp (13 / 4) * (1 + |t₀|) ^ (α - β * σ) * Real.log (|t₀| + 3) := by
  have hPL := PhragmenLindelof.vertical_strip (f := hg α β t₀) (a := 0) (b := b)
    (C := K * Real.exp (13 / 4) * Real.log (|t₀| + 3)) (z := (σ : ℂ) + t₀ * I)
    (hg_differentiable α β t₀).diffContOnCl
    (hg_growth t₀ hb0 hb1 (fun σ h0 h1 => (he σ h0.le h1.le).1))
    (fun z hz => by
      have hz' : z = ((0 : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      have h00 := he 0 le_rfl hb0.le
      refine hg_line_bound le_rfl zero_le_one hK h00.1 h00.2 ?_
      rw [mul_zero, sub_zero]
      simpa using h0 z.im)
    (fun z hz => by
      have hz' : z = ((b : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      have hbb := he b hb0.le le_rfl
      exact hg_line_bound hb0.le hb1 hK hbb.1 hbb.2 (hb z.im))
    (by simpa using hσ0) (by simpa using hσ1)
  rw [norm_hg] at hPL
  have hre : ((σ : ℂ) + t₀ * I).re = σ := by simp
  have him : ((σ : ℂ) + t₀ * I).im = t₀ := by simp
  rw [hre, him, sub_self] at hPL
  set e : ℝ := α - β * σ with he'
  have ha : 0 < (1 + |t₀|) ^ (-e) := by positivity
  have hae : (1 + |t₀|) ^ e * (1 + |t₀|) ^ (-e) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  have hexp : 1 ≤ Real.exp (σ ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
  have hF0 : 0 ≤ ‖Lindelof.F (σ + t₀ * I)‖ := norm_nonneg _
  have key : ‖Lindelof.F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-e)
      ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) := by
    refine le_trans ?_ hPL
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hF0 ha.le)
    nlinarith
  calc ‖Lindelof.F (σ + t₀ * I)‖
      = ‖Lindelof.F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-e) * (1 + |t₀|) ^ e := by
        rw [mul_assoc, mul_comm ((1 + |t₀|) ^ (-e)), hae, mul_one]
    _ ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) * (1 + |t₀|) ^ e := by gcongr
    _ = _ := by ring

/-! ### The theorem -/

/-- **Littlewood (1912): the Riemann hypothesis implies the Lindelöf hypothesis.** Under RH, for
every ε > 0 there is C with |ζ(1/2 + it)| ≤ C |t|^ε for all |t| ≥ 3. -/
theorem lindelof_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ 1 with hεdef
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hδ0 : 0 < ε / 8 := by positivity
  have hδ : ε / 8 ≤ 1 / 4 := by linarith
  obtain ⟨C₁, hC₁, hF⟩ := F_line_b hRH hδ0 hδ (ε := ε / 4) (by positivity)
  obtain ⟨K₀, hK₀, hK₀b⟩ := Lindelof.F_line_bounds
  set b : ℝ := 1 / 2 + 2 * (ε / 8) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by linarith
  set K : ℝ := max C₁ K₀ with hK
  have hK0 : 0 ≤ K := le_trans hC₁ (le_max_left _ _)
  set β : ℝ := (1 / 2 - ε / 4) / b with hβ
  have hβb : β * b = 1 / 2 - ε / 4 := by rw [hβ]; field_simp
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by linarith) hb0.le
  have he : ∀ σ : ℝ, 0 ≤ σ → σ ≤ b → 0 ≤ 3 / 2 - β * σ ∧ 3 / 2 - β * σ ≤ 2 := by
    intro σ h0 h1
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1 hβ0]
    · nlinarith [mul_nonneg hβ0 h0]
  have h0 : ∀ t : ℝ,
      ‖Lindelof.F (t * I)‖ ≤ K * (1 + |t|) ^ (3 / 2 : ℝ) * Real.log (|t| + 3) := by
    intro t
    refine (hK₀b t).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)])
  have hbl : ∀ t : ℝ, ‖Lindelof.F (b + t * I)‖ ≤
      K * (1 + |t|) ^ (3 / 2 - β * b) * Real.log (|t| + 3) := by
    intro t
    rw [hβb, show (3 / 2 : ℝ) - (1 / 2 - ε / 4) = 1 + ε / 4 by ring]
    refine (hF t).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)])
  refine ⟨16 * (K * Real.exp (13 / 4)) / ε, fun t ht => ?_⟩
  have hPL := F_strip_bound_gen (α := 3 / 2) (β := β) hb0 hb1 hK0 he h0 hbl
    (σ := 1 / 2) (t₀ := t) (by norm_num) (by linarith)
  set Kc : ℝ := K * Real.exp (13 / 4) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hβε : 1 - ε ≤ β := by
    by_contra h
    push Not at h
    have : (β - (1 - ε)) * b < 0 := mul_neg_of_neg_of_pos (by linarith) hb0
    have e : (β - (1 - ε)) * b = ε ^ 2 / 4 := by rw [sub_mul, hβb, hb]; ring
    nlinarith
  have hexp : 3 / 2 - β * (1 / 2) ≤ 1 + ε / 2 := by linarith
  have ht1 : 1 ≤ |t| := by linarith
  have ht0 : 0 < |t| := by linarith
  have hcast : (1 / 2 : ℂ) + t * I = ((1 / 2 : ℝ) : ℂ) + t * I := by push_cast; ring
  rw [hcast]
  have hne : ((1 / 2 : ℝ) : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hden : |t| ≤ ‖((1 / 2 : ℝ) : ℂ) + t * I - 1‖ := by
    calc |t| = |(((1 / 2 : ℝ) : ℂ) + t * I - 1).im| := by simp
      _ ≤ _ := Complex.abs_im_le_norm _
  have hζ : ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I)‖ * |t| ≤
      ‖Lindelof.F (((1 / 2 : ℝ) : ℂ) + t * I)‖ := by
    rw [Lindelof.F_eq hne, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
  have hlogt : Real.log (|t| + 3) ≤ 2 * Real.log |t| := by
    have h1 : Real.log (|t| + 3) ≤ Real.log (2 * |t|) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * |t|) = Real.log 2 + Real.log |t| := Real.log_mul (by norm_num) ht0.ne'
    have h3 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogr : Real.log |t| ≤ |t| ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div ht0.le (by positivity)
  have hL : Real.log (|t| + 3) ≤ 4 / ε * |t| ^ (ε / 2) := by
    calc Real.log (|t| + 3) ≤ 2 * Real.log |t| := hlogt
      _ ≤ 2 * (|t| ^ (ε / 2) / (ε / 2)) := by gcongr
      _ = 4 / ε * |t| ^ (ε / 2) := by field_simp; ring
  have hP : (1 + |t|) ^ (3 / 2 - β * (1 / 2)) ≤ 4 * |t| ^ (1 + ε / 2) := by
    calc (1 + |t|) ^ (3 / 2 - β * (1 / 2)) ≤ (1 + |t|) ^ (1 + ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ ≤ (2 * |t|) ^ (1 + ε / 2) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 2 ^ (1 + ε / 2) * |t| ^ (1 + ε / 2) := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 4 * |t| ^ (1 + ε / 2) := by
          gcongr
          calc (2 : ℝ) ^ (1 + ε / 2) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
  have hcomb : |t| ^ (1 + ε / 2) * |t| ^ (ε / 2) = |t| ^ ε * |t| := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add_one ht0.ne']; congr 1; ring
  have hmain : ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I)‖ * |t| ≤
      (16 * Kc / ε * |t| ^ ε) * |t| := by
    refine hζ.trans (hPL.trans ?_)
    have hlog0 : 0 ≤ Real.log (|t| + 3) := by linarith [Lindelof.log_ge_one (t := t)]
    calc Kc * (1 + |t|) ^ (3 / 2 - β * (1 / 2)) * Real.log (|t| + 3)
        ≤ Kc * (4 * |t| ^ (1 + ε / 2)) * (4 / ε * |t| ^ (ε / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hP hKc0) hL hlog0 (by positivity)
      _ = 16 * Kc / ε * (|t| ^ (1 + ε / 2) * |t| ^ (ε / 2)) := by ring
      _ = 16 * Kc / ε * |t| ^ ε * |t| := by rw [hcomb]; ring
  have hfin := le_of_mul_le_mul_right hmain ht0
  refine hfin.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hεε₀) (by positivity)

end LeanClassics.RHLindelof
