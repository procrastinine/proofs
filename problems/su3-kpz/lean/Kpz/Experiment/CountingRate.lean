import Kpz.Experiment.CountingComplex
import Kpz.Experiment.TransferLaw

/-!
# Thermodynamic limit of the counting cocycle, with a rate

lem:twomeas-limit (ii) for the permutation chain on `Λ_N = [1-N, N]`
(`ℓ(Λ_N) = N`), with `z = iλ`.

The manuscript defines `W_λ` by the Dyson series in the quasi-local algebra and compares it with
`W_Λ` through the operator-norm Lieb–Robinson bound.  Here the comparison is made in the
Hilbert–Schmidt norm of `ℋ` with the explicit constants of `volume_step` (`C_LR = 1`,
`v_LR = 32`), and `W_λ(t)` is the vector `countingLimit q z t ∈ ℋ`, the limit of the embedded
finite-volume cocycles `W_{Λ_N}(t)`; `transferCF q z t = ⟨Ω, W_λ(t)⟩` is `τ(W_λ(t))`.

* `countingSeq_step`: `‖W_{Λ_k}(t) - W_{Λ_{k+1}}(t)‖ ≤ e^{tK} t ‖Δ_λ‖ e^{32t-k}`;
* `countingSeq_rate`: `‖W_{Λ_N}(t) - W_λ(t)‖ ≤ 2 t ‖Δ_λ‖ e^{(32+K)t-N}`;
* `twomeas_rate`: `|E e^{iλJ_Λ(t)} - τ(W_λ(t))| ≤ 2 t ‖Δ_λ‖ e^{(32+‖Δ_λ‖)t-N}` for complex `λ`;
* `twomeas_rate_real`: for real `λ` the factor `e^{‖Δ_λ‖t}` is omitted.
-/
noncomputable section
open Matrix Finset NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace Topology
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- The finite-volume cocycle `W_{Λ_N}(t)` as a vector of `ℋ`. -/
def countingSeq (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (t : ℝ) (N : ℕ) : Hs d :=
  emb (1 - (N : ℤ)) (2 * N) (countingC q N z t)

/-- One volume step of the cocycle: Duhamel's formula and `volume_step`. -/
theorem countingSeq_step (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) {t K : ℝ} (ht : 0 ≤ t)
    (hK : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → ‖twistedU q k z r‖ ≤ Real.exp (r * K)) {k : ℕ}
    (hk : 1 ≤ k) :
    ‖countingSeq q z t k - countingSeq q z t (k + 1)‖ ≤
      Real.exp (t * K) * (t * ‖cutC q z‖ * Real.exp (32 * t)) * Real.exp (-1) ^ k := by
  set X := emb (d := d) 0 2 (cutC q z) with hX
  have hXm : X ∈ HL (Iv 0 2) := emb_mem 0 _
  have hXn : ‖X‖ ≤ ‖cutC q z‖ := norm_emb_le 0 _
  have hcmp := countingC_volume_comparison q (by omega : 0 < k) (Nat.le_add_right k 1) z ht hK
  have ca : Continuous fun u => UΛ (1 - (k : ℤ)) (2 * k) u X :=
    ((swapBond d).analytic_KΛloc _ _).continuous_U _
  have cb : Continuous fun u => UΛ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) u X :=
    ((swapBond d).analytic_KΛloc _ _).continuous_U _
  have hbound : ∀ u ∈ Icc (0 : ℝ) t,
      ‖UΛ (1 - (k : ℤ)) (2 * k) u X - UΛ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) u X‖ ≤
        ‖cutC q z‖ * Real.exp (32 * t) * Real.exp (-1) ^ k := by
    intro u hu
    have h := volume_step hXm hk hu.1
    rw [succ_frame, Nat.mul_succ]
    refine h.trans ?_
    have h2 := decay_le (x := 8 * u) (by linarith [hu.1]) k
    have e : ‖X‖ * (8 * u) ^ k / k.factorial * Real.exp (8 * u) =
        ‖X‖ * ((8 * u) ^ k / k.factorial * Real.exp (8 * u)) := by ring
    rw [e]
    calc ‖X‖ * ((8 * u) ^ k / k.factorial * Real.exp (8 * u))
        ≤ ‖cutC q z‖ * Real.exp (4 * (8 * u) - k) :=
          mul_le_mul hXn h2 (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hu.1]) _)
            (Nat.cast_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
      _ ≤ ‖cutC q z‖ * Real.exp (4 * (8 * t) - k) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) (norm_nonneg _)
      _ = ‖cutC q z‖ * Real.exp (32 * t) * Real.exp (-1) ^ k := by
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  have hint := intervalIntegral.integral_mono_on ht
    ((ca.sub cb).norm.intervalIntegrable (μ := volume) 0 t)
    (intervalIntegrable_const (μ := volume)) hbound
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc ‖countingSeq q z t k - countingSeq q z t (k + 1)‖
      ≤ Real.exp (t * K) * ∫ s in (0 : ℝ)..t,
          ‖UΛ (1 - (k : ℤ)) (2 * k) s X - UΛ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) s X‖ := hcmp
    _ ≤ Real.exp (t * K) * (t * (‖cutC q z‖ * Real.exp (32 * t) * Real.exp (-1) ^ k)) :=
        mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = _ := by ring

lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

theorem countingSeq_tendsto_exists (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ W : Hs d, Tendsto (countingSeq q z t) atTop (𝓝 W) := by
  have hK := fun (k : ℕ) (r : ℝ) (hr : 0 ≤ r) => norm_twistedU_le q k z hr
  have hr1 : Real.exp (-1) < 1 := by linarith [exp_neg_one_le_half]
  have hc : CauchySeq fun n => countingSeq q z t (n + 1) := by
    apply cauchySeq_of_le_geometric (Real.exp (-1))
      (Real.exp (t * ‖cutC q z‖) * (t * ‖cutC q z‖ * Real.exp (32 * t)) * Real.exp (-1)) hr1
    intro n
    rw [dist_eq_norm]
    refine (countingSeq_step q z ht hK (by omega : 1 ≤ n + 1)).trans (le_of_eq ?_)
    rw [pow_succ]; ring
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨W, (tendsto_add_atTop_iff_nat 1).mp hW⟩

/-- `W_λ(t)` as a vector of `ℋ`: the limit of the finite-volume cocycles along `Λ_N`. -/
def countingLimit (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (t : ℝ) : Hs d :=
  limUnder atTop (countingSeq q z t)

theorem countingSeq_tendsto (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (countingSeq q z t) atTop (𝓝 (countingLimit q z t)) := by
  obtain ⟨W, hW⟩ := countingSeq_tendsto_exists q z ht
  rw [countingLimit, hW.limUnder_eq]; exact hW

/-- **Rate of the thermodynamic limit of the cocycle** in the Hilbert–Schmidt norm. -/
theorem countingSeq_rate (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) {t K : ℝ} (ht : 0 ≤ t)
    (hK : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → ‖twistedU q k z r‖ ≤ Real.exp (r * K)) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖countingSeq q z t N - countingLimit q z t‖ ≤
      2 * t * ‖cutC q z‖ * Real.exp ((32 + K) * t - N) := by
  have hr2 := exp_neg_one_le_half
  have hr1 : Real.exp (-1) < 1 := by linarith
  have h := dist_limit_of_geometric_steps (countingSeq_tendsto q z ht)
    (c := Real.exp (t * K) * (t * ‖cutC q z‖ * Real.exp (32 * t))) (by positivity)
    (Real.exp_pos _).le hr1 (N₀ := 1) (fun k hk => countingSeq_step q z ht hK hk) hN
  refine h.trans ?_
  have e : Real.exp ((32 + K) * t - N) =
      Real.exp (t * K) * Real.exp (32 * t) * Real.exp (-1) ^ N := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpos : 0 ≤ Real.exp (t * K) * (t * ‖cutC q z‖ * Real.exp (32 * t)) * Real.exp (-1) ^ N := by
    positivity
  have e2 : 2 * t * ‖cutC q z‖ * (Real.exp (t * K) * Real.exp (32 * t) * Real.exp (-1) ^ N) *
      (1 - Real.exp (-1)) =
      Real.exp (t * K) * (t * ‖cutC q z‖ * Real.exp (32 * t)) * Real.exp (-1) ^ N *
        (2 * (1 - Real.exp (-1))) := by ring
  rw [e, div_le_iff₀ (by linarith), e2]
  exact le_mul_of_one_le_right hpos (by linarith)

/-- `τ(W_λ(t))` (lem:twomeas-limit), `z = iλ`. -/
def transferCF (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  ⟪vac d, countingLimit q z t⟫_ℂ

lemma finiteTransferLaw_cexp_inner {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) {N : ℕ}
    (hN : 1 ≤ N) (z : ℂ) (t : ℝ) :
    ∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t = ⟪vac d, countingSeq q z t N⟫_ℂ := by
  rw [finiteTransferLaw_cexp_eq, countingSeq, inner_vac_emb hN, countingC_eq_exp]

/-- `τ(W_{Λ_N}(t)) → τ(W_λ(t))`. -/
theorem finiteTransferLaw_cexp_tendsto {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => ∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t) atTop
      (𝓝 (transferCF q z t)) := by
  have h : Tendsto (fun N => ⟪vac d, countingSeq q z t N⟫_ℂ) atTop (𝓝 (transferCF q z t)) :=
    (tendsto_const_nhds (x := vac d)).inner (countingSeq_tendsto q z ht)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (finiteTransferLaw_cexp_inner hH hN z t).symm

/-- **lem:twomeas-limit (ii)** for the permutation chain on `Λ_N = [1-N, N]`:
`|E e^{iλJ_Λ(t)} - τ(W_λ(t))| ≤ 2 t ‖Δ_λ‖ e^{(32+‖Δ_λ‖)t - N}` for every complex `λ` (`z = iλ`).
The constants `C_LR = 1`, `v_LR = 32` are explicit, and `ℓ(Λ_N) = N`. -/
theorem twomeas_rate {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) {N : ℕ} (hN : 1 ≤ N) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t - transferCF q z t‖ ≤
      2 * t * ‖cutC q z‖ * Real.exp ((32 + ‖cutC q z‖) * t - N) := by
  rw [finiteTransferLaw_cexp_inner hH hN, transferCF, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_vac, one_mul]
  exact countingSeq_rate q z ht (fun k r hr => norm_twistedU_le q k z hr) hN

/-- **lem:twomeas-limit (ii), real `λ`**: for a real counting field `λ = u` the factor
`e^{‖Δ_λ‖t}` is omitted. -/
theorem twomeas_rate_real {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) {N : ℕ} (hN : 1 ≤ N)
    (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ j : ℝ, Complex.exp ((u : ℂ) * Complex.I * j) ∂finiteTransferLaw hH N t -
        transferCF q ((u : ℂ) * Complex.I) t‖ ≤
      2 * t * ‖cutC q ((u : ℂ) * Complex.I)‖ * Real.exp (32 * t - N) := by
  rw [finiteTransferLaw_cexp_inner hH hN, transferCF, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_vac, one_mul]
  have h := countingSeq_rate q ((u : ℂ) * Complex.I) (K := 0) ht (fun k r _ => by
    rw [mul_zero, Real.exp_zero]
    exact (CStarRing.norm_of_mem_unitary (twistedU_real_mem_unitary hH k u r)).le) hN
  rwa [add_zero] at h

end Kpz.Experiment
