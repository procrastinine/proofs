import Kpz.Experiment.WallLimit
import Kpz.Experiment.WallPreparation
import Kpz.Experiment.MeasurementVariance
import Kpz.Experiment.MeasurementTotal

/-!
# The weak domain wall (thm:wall (i)) and the weak polarization step (lem:singlet-response)

For every Hermitian nearest-neighbour bond `η` conserving a Hermitian traceless one-site charge
`q` (`Kpz.Setting.Bond.Conserves`), with `Λ_n = [1-n, n]`, `A_n = ∫_0^t τ^{Λ_n}_u(j_0) du`
(`Bond.frameTransfer`), `Q_L = Σ_{1-n ≤ x ≤ 0} q_x`, `Q_R = Σ_{1 ≤ x ≤ n} q_x` and
`𝒫_μ(t) = ω_μ(∫_0^t τ_u(j_0) du)` (`polarization`):

* `frame_response`: `∂_μ ω^{Λ_n}_μ(A_n)|_{μ=0} = τ((Q_L - Q_R) A_n) = ‖A_n‖²`, because the total
  charge `Q_L + Q_R` is conserved;
* `hasDerivAt_polarization`: **`∂_μ 𝒫_μ(t)|_{μ=0} = V(t) = ‖N_t‖²`**;
* `wall_response`: the finite-volume and infinite-volume statements together.

For the permutation chain (the swap bond), `Kpz.Main.weak_domain_wall` states thm:wall (i)
with `V(t) = χ X_1(t)`, and `Kpz.Main.weak_domain_wall_finite_trace` with finite matrix traces.
-/

noncomputable section
open Filter Set Finset Matrix Real MeasureTheory
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- The derivative of the product density at `μ = 0` is `Q_L - Q_R`, with
`Q_L = Σ_{1-n ≤ x ≤ 0} q_x` and `Q_R = Σ_{1 ≤ x ≤ n} q_x`. -/
lemma emb_wallScore (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Kpz.Setting.emb (1 - n) (2 * n) (wallScore q (1 - n) (2 * n)) = qL q (1 - n) n - qL q 1 n := by
  unfold wallScore
  rw [Kpz.Setting.emb_sum]
  simp_rw [Kpz.Setting.emb_smul, Kpz.Setting.emb_loc]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => ((wallSign (1 - (n : ℤ) + (i : ℤ)) : ℝ) : ℂ) • qv q (1 - (n : ℤ) + (i : ℤ))) (2 * n),
    two_mul, Finset.sum_range_add]
  rw [sub_eq_add_neg (qL q (1 - (n : ℤ)) n)]
  unfold qL
  rw [← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [wallSign, ite_eq_left (by omega), Complex.ofReal_one, one_smul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [wallSign, ite_eq_right (by omega), Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
    congr 2
    push_cast; ring

section Response

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-- **The weak polarization step in finite volume** (proof of lem:singlet-response, of thm:wall):
on `Λ_n = [1-n, n]`, `μ ↦ ω^{Λ_n}_μ(A_n)` has derivative `τ((Q_L - Q_R) A_n)` at `μ = 0`, and
`τ((Q_L - Q_R) A_n) = ‖A_n‖²` because the total charge `Q_L + Q_R` is conserved. -/
theorem frame_response (hc : η.Conserves q) (hqH : qᴴ = q) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun μ => wallExpectation q μ (1 - n) (2 * n) (η.frameTransfer q (1 - n) (2 * n) t))
      (⟪qL q (1 - n) n - qL q 1 n, η.frameTransfer q (1 - n) (2 * n) t⟫_ℂ).re 0 ∧
    (⟪qL q (1 - n) n - qL q 1 n, η.frameTransfer q (1 - n) (2 * n) t⟫_ℂ).re
      = ‖η.frameTransfer q (1 - n) (2 * n) t‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have he := wallExpectation_hasDerivAt hqH (1 - (n : ℤ)) (2 * n)
      (η.frameTransfer q (1 - n) (2 * n) t)
    rwa [emb_wallScore] at he
  · set b : ℤ := 1 - n
    set QL := qL q b n
    set QR := qL q 1 n
    set V := η.UΛ b (2 * n) t
    have hA : η.frameTransfer q b (2 * n) t = QL - V QL := η.frameTransfer_eq hc hn t
    have hf : V (QL + QR) = QL + QR := by
      rw [← qL_total]; exact η.frame_total_fixed hc b (2 * n) t
    have hT : ⟪QL + QR, V QL⟫_ℂ = ⟪QL + QR, QL⟫_ℂ := by
      conv_lhs => lhs; rw [← hf]
      exact (η.analytic_KΛloc b (2 * n)).inner_U t (QL + QR) QL
    have hnorm : ‖QL - V QL‖ ^ 2 = 2 * ‖QL‖ ^ 2 - 2 * (⟪QL, V QL⟫_ℂ).re := by
      rw [norm_sub_rev]
      exact Kpz.Fibre.norm_sub_sq_of_norm_eq (η.norm_UΛ b (2 * n) t QL)
    have e1 : QL - QR = (2 : ℂ) • QL - (QL + QR) := by rw [two_smul]; abel
    rw [hA, hnorm, e1, inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right, hT,
      sub_self, sub_zero, map_ofNat, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    have h2 : (⟪QL, QL⟫_ℂ).re = ‖QL‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) QL
      simpa using this
    simp only [Complex.re_ofNat, Complex.im_ofNat, h2]
    ring

private theorem hasDerivAt_sum_words (hq : trace q = 0) (b : ℤ) (L : ℕ) (A : Hs d) :
    HasDerivAt (fun μ => wallExpectation q μ b L A) (∑ w ∈ wds b L, firstWallWord q A w) 0 := by
  simp_rw [wallExpectation_sum hq]
  apply HasDerivAt.fun_sum
  intro w _
  have h := (hasDerivAt_pow w.support.card (0:ℝ)).mul_const (wallAmplitude q A w)
  cases e : w.support.card with
  | zero => simpa [e,firstWallWord] using h
  | succ n => cases n with
    | zero => simpa [e,firstWallWord] using h
    | succ n => simpa [e,firstWallWord] using h

/-- The linear response is `V(t)`. -/
theorem firstPolarization_eq (hc : η.Conserves q) (hqH : qᴴ = q) (hq : trace q = 0) (t : ℝ) :
    firstPolarization η q t = η.Vt q t := by
  apply tendsto_nhds_unique (frame_derivative_limit η t)
  apply ((η.tendsto_frameTransfer t).norm.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := frame_response η hc hqH hn t
  rw [h.2] at h
  exact h.1.unique (hasDerivAt_sum_words hq _ _ _)

/-- **thm:wall (i), lem:singlet-response, infinite volume**: `∂_μ 𝒫_μ(t)|_{μ=0} = V(t)`. -/
theorem hasDerivAt_polarization (hc : η.Conserves q) (hqH : qᴴ = q) (hq : trace q = 0)
    (t : ℝ) : HasDerivAt (polarization η q t) (η.Vt q t) 0 := by
  rw [← firstPolarization_eq η hc hqH hq t]
  exact hasDerivAt_polarization_words η t

/-- **The weak polarization step** (lem:singlet-response, thm:wall (i)) for every Hermitian
nearest-neighbour bond `η` conserving a Hermitian traceless charge `q`:

1. in finite volume, `∂_μ ω^{Λ_n}_μ(A_n)|_{μ=0} = τ((Q_L - Q_R) A_n) = ‖A_n‖²`;
2. `‖A_n‖² → V(t)`;
3. for every `μ`, `ω^{Λ_n}_μ(A_n) → 𝒫_μ(t)`;
4. `∂_μ 𝒫_μ(t)|_{μ=0} = V(t)`. -/
theorem wall_response (hc : η.Conserves q) (hqH : qᴴ = q) (hq : trace q = 0) (t : ℝ) :
    (∀ n : ℕ, 0 < n →
      HasDerivAt (fun μ => wallExpectation q μ (1 - n) (2 * n)
          (η.frameTransfer q (1 - n) (2 * n) t))
        (⟪qL q (1 - n) n - qL q 1 n, η.frameTransfer q (1 - n) (2 * n) t⟫_ℂ).re 0 ∧
      (⟪qL q (1 - n) n - qL q 1 n, η.frameTransfer q (1 - n) (2 * n) t⟫_ℂ).re
        = ‖η.frameTransfer q (1 - n) (2 * n) t‖ ^ 2) ∧
    Tendsto (fun n : ℕ => ‖η.frameTransfer q (1 - n) (2 * n) t‖ ^ 2) atTop (𝓝 (η.Vt q t)) ∧
    (∀ μ : ℝ, Tendsto (fun n : ℕ => wallExpectation q μ (1 - n) (2 * n)
        (η.frameTransfer q (1 - n) (2 * n) t)) atTop (𝓝 (polarization η q t μ))) ∧
    HasDerivAt (polarization η q t) (η.Vt q t) 0 :=
  ⟨fun _ hn => frame_response η hc hqH hn t, (η.tendsto_frameTransfer t).norm.pow 2,
    frame_polarization_limit η hq t, hasDerivAt_polarization η hc hqH hq t⟩

end Response

/-- `A_n = Q_L - τ^{Λ_n}_t(Q_L)` for the permutation chain, as the embedded finite matrix. -/
lemma finiteBondTransfer_eq_emb (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0<n) (t : ℝ) :
    finiteBondTransfer q (1-(n:ℤ)) (2*n) t =
      emb (1-(n:ℤ)) (2*n) (leftCharge q n - heisenberg t (leftCharge q n)) := by
  rw [finiteBondTransfer_eq, finite_charge_change q n hn t]

/-- Normalized biased trace of the actual charge leaving the left half of a finite open chain. -/
def wallTraceTransfer (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t μ : ℝ) : ℝ :=
  (((d:ℂ)^(2*n))⁻¹ * trace (wallDensity q μ (1-(n:ℤ)) (2*n) *
    (leftCharge q n - heisenberg t (leftCharge q n)))).re

theorem wallTraceTransfer_state (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t μ : ℝ) :
    wallTraceTransfer q n t μ = (trace (wallState q μ (1-(n:ℤ)) (2*n) *
      (leftCharge q n - heisenberg t (leftCharge q n)))).re := by
  simp [wallTraceTransfer,wallState,smul_mul_assoc,trace_smul,Complex.real_smul]

theorem wallTraceTransfer_unbiased (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ) :
    wallTraceTransfer q n t 0 = 0 := by
  have hdens : wallDensity q 0 (1-(n:ℤ)) (2*n)=1 := by simp [wallDensity,wallSite,tpv_one]
  rw [wallTraceTransfer,hdens,one_mul,trace_sub,heisenberg,trace_mul_cycle,←spinUnitary_add,
    neg_add_cancel,spinUnitary_zero,one_mul,sub_self,mul_zero,Complex.zero_re]

theorem wallTraceTransfer_eq {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (n : ℕ) (hn : 0<n) (t μ : ℝ) :
    wallTraceTransfer q n t μ = wallExpectation q μ (1-(n:ℤ)) (2*n)
      (finiteBondTransfer q (1-(n:ℤ)) (2*n) t) := by
  rw [wallTraceTransfer,←wallExpectation_trace hH,finiteBondTransfer_eq_emb q n hn t]

end Kpz.Experiment
namespace Kpz.Main

open Kpz.CurrentBound Kpz.Setting Kpz.Transport
open Kpz.Lax Kpz.Experiment
variable {d : ℕ} [NeZero d]

/-- First take the thermodynamic limit of the biased product-state transfer at fixed μ and t,
then differentiate the resulting function at μ=0. -/
theorem weak_domain_wall {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) (t : ℝ) :
    (∀ μ : ℝ, Tendsto (fun n : ℕ => wallExpectation q μ (1-(n:ℤ)) (2*n)
        (finiteBondTransfer q (1-(n:ℤ)) (2*n) t)) atTop (𝓝 (wallTransfer q t μ))) ∧
    HasDerivAt (wallTransfer q t) (chi q*(∑' x : ℤ, |(x:ℝ)| * ct q t x)) 0 := by
  refine ⟨frame_polarization_limit (swapBond d) hq t,?_⟩
  rw [←norm_Nt_sq hH h0 hq t,←Nt_swap,←(swapBond d).Vt_eq_norm_Nt]
  exact hasDerivAt_polarization (swapBond d) (swap_conserves q) hH hq t

/-- The thermodynamic response and its finite-volume derivatives, using ordinary finite matrix traces. -/
theorem weak_domain_wall_finite_trace {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) (t : ℝ) :
    (∀ μ : ℝ, Tendsto (fun n : ℕ => wallTraceTransfer q n t μ) atTop (𝓝 (wallTransfer q t μ))) ∧
    (∀ n : ℕ, 0<n → HasDerivAt (wallTraceTransfer q n t) (‖finiteBondTransfer q (1-(n:ℤ)) (2*n) t‖^2) 0) ∧
    HasDerivAt (wallTransfer q t) (chi q*(∑' x : ℤ, |(x:ℝ)| * ct q t x)) 0 := by
  refine ⟨fun μ => (frame_polarization_limit (swapBond d) hq t μ).congr' ?_,fun n hn => ?_,
    (weak_domain_wall hH h0 hq t).2⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (wallTraceTransfer_eq hH n hn t μ).symm
  · have h := frame_response (swapBond d) (swap_conserves q) hH hn t
    rw [h.2] at h
    simpa only [funext (wallTraceTransfer_eq hH n hn t)] using h.1

theorem wall_transfer_unbiased {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) (t : ℝ) :
    wallTransfer q t 0=0 := by
  apply tendsto_nhds_unique ((weak_domain_wall_finite_trace hH h0 hq t).1 0)
  simpa only [wallTraceTransfer_unbiased] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

theorem weak_domain_wall_bounds (hd : 2 ≤ d) : ∃ a C t₀ : ℝ, 0<a ∧
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 → ∀ t : ℝ, t₀≤t →
      chi q*(a*t^((2:ℝ)/3)*exp (-C*Phi (log t))) ≤ deriv (wallTransfer q t) 0 ∧
      deriv (wallTransfer q t) 0 ≤ chi q*(C*t^((2:ℝ)/3)*exp (C*Phi (log t))) := by
  obtain ⟨a,C,t₀,ha,H⟩ := bond hd
  refine ⟨a,C,t₀,ha,fun q hH h0 hq t ht => ?_⟩
  rw [(weak_domain_wall hH h0 hq t).2.deriv]
  obtain ⟨hl,hu⟩ := H q hH h0 hq t ht
  exact ⟨mul_le_mul_of_nonneg_left hl (chi_pos hH h0).le,mul_le_mul_of_nonneg_left hu (chi_pos hH h0).le⟩
end Kpz.Main

