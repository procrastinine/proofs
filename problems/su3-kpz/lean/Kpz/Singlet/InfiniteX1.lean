import Kpz.Fibre.Dynamics
import Kpz.Singlet.InfiniteChain
import Kpz.Transport.CutIdentity

/-!
# The cut identity for a general bond and `X₁(t)` for the singlet-projector chain

For a Hermitian nearest-neighbour bond `η` conserving a Hermitian, traceless, nonzero one-site
charge `q`, let `c_t(x) = τ(q_x τ_t(q_0))/χ` be the charge correlation of the infinite chain
(`Kpz.Setting.Bond.ct`) and

  `X₁(t) = Σ_x |x| c_t(x)`        (before lem:Xp-formula; `Kpz.Singlet.bondX1`).

* `bondX1_summable`: the series defining `X₁(t)` converges absolutely.
* `vt_eq_chi_mul_bondX1`: **the cut identity** eq:cut-identity for the bond `η`:
  `V(t) = ‖∫_0^t τ_u(j_0) du‖² = χ X₁(t)`.

The proof is that of `Kpz.Transport.cut_identity` (Part I): the integrated continuity equation
`τ_t(q_x) - q_x = 𝖲^{x-1} N - 𝖲^x N` with `N = ∫_0^t τ_u(j_0) du`, telescoping over
`x = 1, …, L`, the Gram matrix of the displacements `τ_t(q_x) - q_x`, and `L → ∞`. Part I uses
the reflection symmetry `c_t(-x) = c_t(x)`; here it is not needed, because the Gram matrix only
involves the symmetrization `(c_t(m) + c_t(-m))/2`, and `Σ_m |m| c_t(-m) = Σ_m |m| c_t(m)`.
So the cut identity holds for every Hermitian bond that conserves the charge.

For the singlet-projector chain (def:singlet; the bond `Kpz.Singlet.sBond J`)
and every unitary `J` and Hermitian `X ≠ 0` with `Xᵀ J = -J X`:

* `singlet_vt_eq`: `V(t) = χ X₁(t)` (sec:singlet, the paragraph before thm:singlet-bond, last sentence);
* `tendsto_transferVariance_X1`: the transfer variances of the open chains of `2n` sites converge
  to `χ X₁(t)`;
* `singlet_X1_bounds`: for `d ≥ 3`, `X₁(t) ≤ C √(1 + |t|)` and `c √|t| ≤ X₁(t)` for `|t| ≥ t₀`,
  with constants depending only on `d` (from `Kpz.Singlet.Vt_bounds`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

open Kpz.CurrentBound Kpz.Rows Kpz.Setting

open Kpz.Fibre (ShL ShL_apply)

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The first absolute moment of the charge correlation -/

/-- `X₁(t) = Σ_x |x| c_t(x)` (before lem:Xp-formula) for the chain of the bond `η` and the charge `q`, with
`c_t(x) = Re ⟨q_x, τ_t(q_0)⟩/χ` (`Kpz.Setting.Bond.ct`). -/
def bondX1 (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : ℝ :=
  ∑' x : ℤ, |(x : ℝ)| * η.ct q t x

section Moments

variable (η : Bond d)

lemma ct_abs_summable (hq : trace q = 0) (t : ℝ) : Summable fun m : ℤ => |η.ct q t m| :=
  Summable.of_nonneg_of_le (fun m => abs_nonneg _)
    (fun m => by nlinarith [abs_nonneg (η.ct q t m), sq_nonneg (m : ℝ)])
    (η.ct_summable hq t)

lemma ct_summable' (hq : trace q = 0) (t : ℝ) : Summable fun m : ℤ => η.ct q t m :=
  (ct_abs_summable η hq t).of_abs

lemma ct_moment_summable (hq : trace q = 0) (t : ℝ) :
    Summable fun m : ℤ => |(m : ℝ)| * |η.ct q t m| :=
  Summable.of_nonneg_of_le (fun m => by positivity) (fun m => by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [sq_abs (m : ℝ), sq_nonneg (|(m : ℝ)| - 1)]) (η.ct_summable hq t)

/-- **The series `X₁(t) = Σ_x |x| c_t(x)` converges absolutely.** -/
theorem bondX1_summable (hq : trace q = 0) (t : ℝ) :
    Summable fun x : ℤ => |(x : ℝ)| * η.ct q t x :=
  (ct_moment_summable η hq t).of_norm_bounded (fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_abs])

/-- The symmetrized correlation `(c_t(m) + c_t(-m))/2`. -/
def ctSym (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (m : ℤ) : ℝ := (η.ct q t m + η.ct q t (-m)) / 2

lemma ctSym_even (t : ℝ) (m : ℤ) : ctSym η q t (-m) = ctSym η q t m := by
  unfold ctSym; rw [neg_neg]; ring

lemma ct_neg_summable (hq : trace q = 0) (t : ℝ) : Summable fun m : ℤ => η.ct q t (-m) :=
  (Equiv.neg ℤ).summable_iff.2 (ct_summable' η hq t)

lemma ctSym_summable (hq : trace q = 0) (t : ℝ) : Summable fun m : ℤ => ctSym η q t m :=
  ((ct_summable' η hq t).add (ct_neg_summable η hq t)).div_const 2

lemma ctSym_moment_summable (hq : trace q = 0) (t : ℝ) :
    Summable fun m : ℤ => |(m : ℝ)| * |ctSym η q t m| := by
  have h1 := ct_moment_summable η hq t
  have h2 : Summable fun m : ℤ => |(m : ℝ)| * |η.ct q t (-m)| := by
    have := (Equiv.neg ℤ).summable_iff.2 h1
    refine this.congr fun m => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, abs_neg]
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.add h2)
  unfold ctSym
  rw [abs_div, abs_two]
  have := abs_add_le (η.ct q t m) (η.ct q t (-m))
  have hm := abs_nonneg (m : ℝ)
  have e : |(m : ℝ)| * (|η.ct q t m + η.ct q t (-m)| / 2)
      ≤ |(m : ℝ)| * (|η.ct q t m| + |η.ct q t (-m)|) := by
    apply mul_le_mul_of_nonneg_left _ hm
    linarith [abs_nonneg (η.ct q t m + η.ct q t (-m))]
  linarith

lemma tsum_ct_neg (t : ℝ) : ∑' m : ℤ, η.ct q t (-m) = ∑' m : ℤ, η.ct q t m :=
  (Equiv.neg ℤ).tsum_eq (fun m => η.ct q t m)

lemma ctSym_sum (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ∑' m : ℤ, ctSym η q t m = 1 := by
  unfold ctSym
  rw [tsum_div_const, (ct_summable' η hq t).tsum_add (ct_neg_summable η hq t), tsum_ct_neg,
    η.ct_sum hc hqH hq0 hq t]
  norm_num

lemma tsum_abs_mul_ctSym (hq : trace q = 0) (t : ℝ) :
    ∑' m : ℤ, |(m : ℝ)| * ctSym η q t m = bondX1 η q t := by
  have h1 := bondX1_summable η hq t
  have h2 : Summable fun m : ℤ => |(m : ℝ)| * η.ct q t (-m) := by
    have := (Equiv.neg ℤ).summable_iff.2 h1
    refine this.congr fun m => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, abs_neg]
  have h3 : ∑' m : ℤ, |(m : ℝ)| * η.ct q t (-m) = ∑' m : ℤ, |(m : ℝ)| * η.ct q t m := by
    have := (Equiv.neg ℤ).tsum_eq (fun m : ℤ => |(m : ℝ)| * η.ct q t m)
    rw [← this]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, abs_neg]
  unfold ctSym bondX1
  have e : ∀ m : ℤ, |(m : ℝ)| * ((η.ct q t m + η.ct q t (-m)) / 2)
      = (|(m : ℝ)| * η.ct q t m + |(m : ℝ)| * η.ct q t (-m)) / 2 := fun m => by ring
  simp_rw [e]
  rw [tsum_div_const, h1.tsum_add h2, h3]
  ring

end Moments

/-! ### The Gram matrix of the charge displacements -/

section Gram

variable (η : Bond d)

lemma inner_qv_U_qv' (x y : ℤ) (t : ℝ) :
    ⟪qv q x, η.U t (qv q y)⟫_ℂ = ⟪qv q (x - y), η.U t (qv q 0)⟫_ℂ := by
  have e1 : qv q x = Sh y (qv q (x - y)) := by rw [Sh_qv]; congr 1; ring
  have e2 : qv q y = Sh y (qv q 0) := by rw [Sh_qv, zero_add]
  rw [e1, e2, η.U_Sh, (Sh y).inner_map_map]

lemma re_inner_qv_U_qv' (hqH : qᴴ = q) (hq0 : q ≠ 0) (x y : ℤ) (t : ℝ) :
    (⟪qv q x, η.U t (qv q y)⟫_ℂ).re = chi q * η.ct q t (x - y) := by
  rw [inner_qv_U_qv']
  unfold Bond.ct
  have := (chi_pos hqH hq0).ne'
  field_simp

/-- `Re ⟨τ_t(q_x) - q_x, τ_t(q_y) - q_y⟩ = 2χ (δ_{xy} - (c_t(x-y) + c_t(y-x))/2)`. -/
lemma re_inner_dq' (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) (x y : ℤ) :
    (⟪η.U t (qv q x) - qv q x, η.U t (qv q y) - qv q y⟫_ℂ).re
      = 2 * chi q * ((if x = y then 1 else 0) - ctSym η q t (x - y)) := by
  have h1 : (⟪η.U t (qv q x), qv q y⟫_ℂ).re = chi q * η.ct q t (-(x - y)) := by
    rw [← inner_conj_symm, Complex.conj_re, re_inner_qv_U_qv' η hqH hq0,
      show y - x = -(x - y) by ring]
  have h2 := re_inner_qv_U_qv' η hqH hq0 x y t
  rw [inner_sub_left, inner_sub_right, inner_sub_right, η.inner_U, inner_qv_qv hqH hq]
  simp only [Complex.sub_re]
  rw [h1, h2]
  unfold ctSym
  split_ifs <;> simp <;> ring

end Gram

/-! ### The integrated continuity equation -/

section Continuity

variable (η : Bond d)

/-- `τ_t(q_x) - q_x = 𝖲^{x-1} N_t - 𝖲^x N_t`. -/
lemma U_qv_sub' (hc : η.Conserves q) (x : ℤ) (t : ℝ) :
    η.U t (qv q x) - qv q x = Sh (x - 1) (η.Nt q t) - Sh x (η.Nt q t) := by
  have hcont : Continuous fun u : ℝ => η.U u (η.jv q 0) := η.continuous_U _
  have hi : ∀ n : ℤ, IntervalIntegrable (fun u : ℝ => ShL n (η.U u (η.jv q 0))) volume 0 t :=
    fun n => ((ShL n).continuous.comp hcont).intervalIntegrable _ _
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u => η.U u (qv q x))
      (ShL (x - 1) (η.U u (η.jv q 0)) - ShL x (η.U u (η.jv q 0))) u := by
    intro u _
    have h := η.hasDerivAt_U_qv hc x u
    have e : η.U u (η.jv q (x - 1) - η.jv q x)
        = ShL (x - 1) (η.U u (η.jv q 0)) - ShL x (η.U u (η.jv q 0)) := by
      rw [map_sub, ShL_apply, ShL_apply, ← η.U_Sh, ← η.U_Sh, η.Sh_jv, η.Sh_jv, zero_add,
        zero_add]
    rwa [e] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi (x - 1)).sub (hi x))
  rw [η.U_zero] at h
  rw [← h, intervalIntegral.integral_sub (hi _) (hi _),
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable _ _)]
  rfl

/-- Telescoping: `Σ_{x=1}^{L} (τ_t(q_x) - q_x) = N_t - 𝖲^L N_t`. -/
lemma sum_U_qv' (hc : η.Conserves q) (t : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))
      = η.Nt q t - Sh (L : ℤ) (η.Nt q t) := by
  have h : ∀ i : ℕ, η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1)
      = Sh (i : ℤ) (η.Nt q t) - Sh ((i + 1 : ℕ) : ℤ) (η.Nt q t) := by
    intro i
    have e1 : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
    have e2 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    rw [U_qv_sub' η hc, e1, e2]
  rw [Finset.sum_congr rfl (fun i _ => h i),
    Finset.sum_range_sub' (fun i : ℕ => Sh (i : ℤ) (η.Nt q t))]
  simp [Sh_zero]

/-- `N_t ⊥ 1`. -/
lemma Nt_mem_H0 (hc : η.Conserves q) (t : ℝ) : η.Nt q t ∈ H0 := by
  rw [mem_H0]
  have h1 := tau_eq_inner (η.Nt q t)
  unfold tau at h1
  rw [h1]
  have hcont : Continuous fun u : ℝ => η.U u (η.jv q 0) := η.continuous_U _
  have h2 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (innerSL ℂ (Setting.one : Hs d)) (hcont.intervalIntegrable 0 t)
  have h3 : ∀ u : ℝ, innerSL ℂ (Setting.one : Hs d) (η.U u (η.jv q 0)) = 0 := by
    intro u
    rw [innerSL_apply_apply, η.inner_one_U, ← tau_eq_inner]
    exact η.jv_mem_H0 hc 0
  simp only [h3, intervalIntegral.integral_zero] at h2
  rw [← innerSL_apply_apply, Bond.Nt, ← h2]

end Continuity

/-! ### The cut identity -/

section Cut

variable (η : Bond d)

/-- `‖Σ_{x=1}^{L} (τ_t(q_x) - q_x)‖² = 2χ Σ_m min(|m|, L) (c_t(m) + c_t(-m))/2`. -/
lemma norm_sum_dq_sq' (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (t : ℝ) (L : ℕ) :
    ‖∑ i ∈ Finset.range L, (η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))‖ ^ 2
      = 2 * chi q * ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * ctSym η q t m := by
  have hs := ctSym_summable η hq t
  have hs1 := ctSym_moment_summable η hq t
  induction L with
  | zero =>
    have h0 : ∀ m : ℤ, min |(m : ℝ)| ((0 : ℕ) : ℝ) * ctSym η q t m = 0 := fun m => by
      rw [Nat.cast_zero, min_eq_right (abs_nonneg _), zero_mul]
    simp only [h0, tsum_zero, Finset.range_zero, Finset.sum_empty, norm_zero]
    norm_num
  | succ L ih =>
    have hγ : ∀ i n : ℕ,
        (⟪η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1),
          η.U t (qv q (((i + n : ℕ) : ℤ) + 1)) - qv q (((i + n : ℕ) : ℤ) + 1)⟫_ℂ).re
          = 2 * chi q * ((if n = 0 then 1 else 0) - ctSym η q t n) := by
      intro i n
      rw [re_inner_dq' η hqH hq0 hq]
      have e1 : (i : ℤ) + 1 - (((i + n : ℕ) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
      have e2 : ((i : ℤ) + 1 = ((i + n : ℕ) : ℤ) + 1) ↔ n = 0 := by
        push_cast; omega
      rw [e1, ctSym_even]
      simp only [e2]
    rw [Kpz.Transport.norm_sum_succ_sq (fun i : ℕ => η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))
      (fun n : ℕ => 2 * chi q * ((if n = 0 then 1 else 0) - ctSym η q t n)) hγ L, ih,
      Kpz.Transport.tsum_min_succ (fun m => ctSym η q t m) hs hs1 L,
      ctSym_sum η hc hqH hq0 hq t,
      Kpz.Transport.sum_Icc_even (fun m => ctSym η q t m) (fun m => ctSym_even η t m) L]
    have e3 : ∑ n ∈ Finset.range L,
        2 * chi q * ((if n + 1 = 0 then (1 : ℝ) else 0) - ctSym η q t ((n + 1 : ℕ) : ℤ))
        = -(2 * chi q * ∑ n ∈ Finset.range L, ctSym η q t ((n : ℤ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      push_cast
      ring
    rw [e3]
    simp only [↓reduceIte, Nat.cast_zero]
    ring

/-- **The cut identity for a general bond** (eq:cut-identity, first and last
members): for every Hermitian nearest-neighbour bond `η` that conserves a Hermitian, traceless,
nonzero one-site charge `q`, and every real `t`,

  `V(t) = ‖∫_0^t τ_u(j_0) du‖² = χ Σ_x |x| c_t(x) = χ X₁(t)`.

No reflection symmetry of the bond is assumed. -/
theorem vt_eq_chi_mul_bondX1 (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (t : ℝ) :
    η.Vt q t = chi q * bondX1 η q t := by
  rw [η.Vt_eq_norm_Nt, ← tsum_abs_mul_ctSym η hq t]
  have hs1 := ctSym_moment_summable η hq t
  have hL : ∀ L : ℕ, 2 * ‖η.Nt q t‖ ^ 2 - 2 * (⟪η.Nt q t, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re
      = 2 * chi q * ∑' m : ℤ, min |(m : ℝ)| (L : ℝ) * ctSym η q t m := by
    intro L
    rw [← norm_sum_dq_sq' η hc hqH hq0 hq t L, sum_U_qv' η hc, ← norm_sub_rev,
      Kpz.Fibre.norm_sub_sq_of_norm_eq ((Sh (L : ℤ)).norm_map (η.Nt q t))]
  have h1 : Tendsto (fun L : ℕ => 2 * ‖η.Nt q t‖ ^ 2
        - 2 * (⟪η.Nt q t, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re)
      atTop (𝓝 (2 * ‖η.Nt q t‖ ^ 2 - 2 * (0 : ℂ).re)) :=
    tendsto_const_nhds.sub
      (((Complex.continuous_re.tendsto 0).comp
        (Kpz.Transport.tendsto_inner_Sh (Nt_mem_H0 η hc t))).const_mul 2)
  have h2 : Tendsto (fun L : ℕ => 2 * ‖η.Nt q t‖ ^ 2
        - 2 * (⟪η.Nt q t, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re)
      atTop (𝓝 (2 * chi q * ∑' m : ℤ, |(m : ℝ)| * ctSym η q t m)) := by
    simp only [hL]
    exact (Kpz.Transport.tendsto_tsum_min (fun m => ctSym η q t m) hs1).const_mul _
  have h3 := tendsto_nhds_unique h1 h2
  rw [Complex.zero_re] at h3
  linarith

end Cut

/-! ### The singlet-projector chain -/

/-- A Hermitian `X` with `Xᵀ J = -J X` for a unitary `J` is traceless (proof of lem:alternating,
last sentence). -/
lemma trace_eq_zero_of_skew {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hXJ : Xᵀ * J = -(J * X)) : trace X = 0 := by
  have hJ1 : J * Jᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hJ
    rwa [star_eq_conjTranspose] at this
  have hJ2 : Jᴴ * J = 1 := mul_eq_one_comm.1 hJ1
  have h1 : Xᵀ = -(J * X * Jᴴ) := by
    calc Xᵀ = Xᵀ * (J * Jᴴ) := by rw [hJ1, Matrix.mul_one]
      _ = (Xᵀ * J) * Jᴴ := by rw [Matrix.mul_assoc]
      _ = -(J * X * Jᴴ) := by rw [hXJ, Matrix.neg_mul]
  have h2 : trace Xᵀ = -trace X := by
    rw [h1, trace_neg, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hJ2, Matrix.mul_one]
  rw [trace_transpose] at h2
  linear_combination (1 / 2 : ℂ) * h2

/-- `χ = tr(X²)/d` is the susceptibility of `Kpz/Singlet/Defs.lean`. -/
lemma susceptibility_eq_chi (X : Matrix (Fin d) (Fin d) ℂ) : susceptibility X = chi X := rfl

/-- **The cut identity for the singlet-projector chain** (sec:singlet, the paragraph before thm:singlet-bond, last sentence): for every
unitary `J` and every Hermitian `X ≠ 0` with `Xᵀ J = -J X`, `V(t) = χ X₁(t)`. -/
theorem singlet_vt_eq {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hX : Xᴴ = X) (hX0 : X ≠ 0) (hXJ : Xᵀ * J = -(J * X)) (t : ℝ) :
    (sBond J).Vt X t = susceptibility X * bondX1 (sBond J) X t :=
  vt_eq_chi_mul_bondX1 (sBond J) (sBond_conserves J X hX hXJ) hX hX0
    (trace_eq_zero_of_skew hJ hXJ) t

/-- The transfer variances of the open singlet-projector chains of `2n` sites converge to
`χ X₁(t)`. -/
theorem tendsto_transferVariance_X1 {J X : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J ∈ unitaryGroup (Fin d) ℂ) (hX : Xᴴ = X) (hX0 : X ≠ 0) (hXJ : Xᵀ * J = -(J * X))
    (t : ℝ) :
    Tendsto (fun n : ℕ => transferVariance J X n t) atTop
      (𝓝 (susceptibility X * bondX1 (sBond J) X t)) := by
  rw [← singlet_vt_eq hJ hX hX0 hXJ t]
  exact tendsto_transferVariance J X hX hXJ t

/-- **`X₁(t) ≍ √|t|` for the singlet-projector chain** (thm:singlet-bond, first
claim). For `d ≥ 3` there are constants `0 < c`, `0 < C`, `0 < t₀` depending only on `d` such
that for every unitary `J` and every Hermitian `X ≠ 0` with `Xᵀ J = -J X`, the first absolute
moment `X₁(t) = Σ_x |x| c_t(x)` of the infinite-chain charge correlation obeys
`X₁(t) ≤ C √(1 + |t|)` for all `t`, and `c √|t| ≤ X₁(t)` for `|t| ≥ t₀`. -/
theorem singlet_X1_bounds (hd : 3 ≤ d) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₀ ∧
    ∀ J X : Matrix (Fin d) (Fin d) ℂ, J ∈ unitaryGroup (Fin d) ℂ → Xᴴ = X → X ≠ 0 →
      Xᵀ * J = -(J * X) → ∀ t : ℝ,
        bondX1 (sBond J) X t ≤ C * Real.sqrt (1 + |t|) ∧
        (t₀ ≤ |t| → c * Real.sqrt |t| ≤ bondX1 (sBond J) X t) := by
  obtain ⟨c, C, t₀, hc, hC, ht₀, h⟩ := Vt_bounds (d := d) hd
  refine ⟨c, C, t₀, hc, hC, ht₀, fun J X hJ hX hX0 hXJ t => ?_⟩
  have hχ : 0 < susceptibility X := chi_pos hX hX0
  obtain ⟨hu, hl⟩ := h J X hJ hX hXJ t
  rw [singlet_vt_eq hJ hX hX0 hXJ t] at hu hl
  refine ⟨?_, fun ht => ?_⟩
  · have : susceptibility X * bondX1 (sBond J) X t
        ≤ susceptibility X * (C * Real.sqrt (1 + |t|)) := by linarith
    exact le_of_mul_le_mul_left this hχ
  · have h2 := hl ht
    have : susceptibility X * (c * Real.sqrt |t|)
        ≤ susceptibility X * bondX1 (sBond J) X t := by linarith
    exact le_of_mul_le_mul_left this hχ

end Kpz.Singlet
