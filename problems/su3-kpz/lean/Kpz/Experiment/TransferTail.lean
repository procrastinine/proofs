import Kpz.Experiment.AveragedCuts
import Kpz.Experiment.Hoeffding
import Kpz.Experiment.TwistBound
import Kpz.Experiment.TransferLaw
import Kpz.Experiment.CountingMomentsLimit

/-!
# Tail bounds for the transferred charge

Third step of the proof of thm:transfer-moments.

* `finite_tail_le`: on `[-N+1, N]`, by Hoeffding's inequality for `J_0 - J̄_L` and Chebyshev's
  inequality for `J̄_L`,
  `P(|J_Λ(t)| > u) ≤ 4 exp(-u²/(32M²L)) + (4/u²) E J̄_L²` (proof of thm:transfer-moments);
* `transferLaw_tail`: by the portmanteau theorem and the averaged-cut bound, on the infinite chain
  `P(|J(t)| > u) ≤ 4 exp(-u²/(32M²L)) + K t^{4/3} e^{CΦ(log t)}/(L u²)` for all `L ≥ 1`, `u > 0`,
  `t ≥ e` (proof of thm:transfer-moments);
* `transferLaw_exp_le`: `E e^{sJ(t)} ≤ exp(t · 2|s|‖q‖e^{2|s|‖q‖})` on the infinite chain
  (lem:twomeas-limit (i), (iii) at `λ = ∓is`).
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology ENNReal
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax Kpz.Transport
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
lemma cutW_sq_sum_le (N L : ℕ) : ∑ i, cutW N L i ^ 2 ≤ L := by
  have hpt : ∀ i : Fin (2 * N), cutW N L i ^ 2 ≤
      (fun k : ℕ => if N ≤ k ∧ k < N + L then (1 : ℝ) else 0) (i : ℕ) := by
    intro i
    unfold cutW
    dsimp only
    split_ifs with h
    · have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have h1 : (((i : ℕ) - N : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : (i : ℕ) - N ≤ L)
      have h0 : (0 : ℝ) ≤ (((i : ℕ) - N : ℕ) : ℝ) := Nat.cast_nonneg _
      have hw0 : 0 ≤ ((L : ℝ) - (((i : ℕ) - N : ℕ) : ℝ)) / L := div_nonneg (by linarith) hL.le
      have hw1 : ((L : ℝ) - (((i : ℕ) - N : ℕ) : ℝ)) / L ≤ 1 := by
        rw [div_le_one hL]; linarith
      nlinarith
    · norm_num
  calc ∑ i, cutW N L i ^ 2
      ≤ ∑ i : Fin (2 * N), (fun k : ℕ => if N ≤ k ∧ k < N + L then (1 : ℝ) else 0) (i : ℕ) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ k ∈ range (2 * N), (if N ≤ k ∧ k < N + L then (1 : ℝ) else 0) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => if N ≤ k ∧ k < N + L then (1 : ℝ) else 0) (2 * N)
    _ = (((range (2 * N)).filter (fun k => N ≤ k ∧ k < N + L)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ ((Finset.Ico N (N + L)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun k hk => by
          rw [Finset.mem_filter] at hk; exact Finset.mem_Ico.2 hk.2)
    _ = L := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **Tail bound in finite volume** (proof of thm:transfer-moments).  Let `g q g^*` be real diagonal with
centred entries `μ`, `|μ| ≤ M`.  On `[-N+1, N]`, for `L ≥ 1` and `u > 0`,
`P(|J_Λ(t)| > u) ≤ 4 exp(-u²/(32M²L)) + (4/u²) E J̄_L²`,
where `J̄_L` is the average of the transfers through the cuts `(r, r+1)`, `1 ≤ r ≤ L`. -/
theorem finite_tail_le {q G : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hG : G * Gᴴ = 1)
    {μ : Fin d → ℝ} (hμ : G * q * Gᴴ = diagonal fun c => (μ c : ℂ)) (hμ0 : ∑ c, μ c = 0)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ c, |μ c| ≤ M) {N L : ℕ} (hL : 0 < L) (t : ℝ) {u : ℝ}
    (hu : 0 < u) :
    (finiteTransferLaw hH N t).real {x : ℝ | u < |x|} ≤
      4 * Real.exp (-(u ^ 2 / (32 * M ^ 2 * L))) +
        4 / u ^ 2 * ∫ j, j ^ 2 ∂twoLaw (spinUnitary d (2 * N) (-t))
          (colSum μ (leftW N + cutW N L)) := by
  set V := spinUnitary d (2 * N) (-t) with hVdef
  have hV1 : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary _)
  have hV2 : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary _)
  have hcard : (Fintype.card (Cfg d (2 * N)) : ℝ)⁻¹ = ((d : ℝ) ^ (2 * N))⁻¹ := by rw [card_Cfg]
  set Q := colSum μ (leftW N) with hQ
  set g := colSum μ (cutW N L) with hg
  set F := colSum μ (leftW N + cutW N L) with hFdef
  have hF : ∀ σ, F σ = Q σ + g σ := fun σ => colSum_add μ _ _ σ
  set e := Real.exp (-(u ^ 2 / (32 * M ^ 2 * L))) with he
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hoeff : (∑ σ : Cfg d (2 * N), if u / 4 ≤ |g σ| then (1 : ℝ) else 0) / (d : ℝ) ^ (2 * N) ≤
      2 * e := by
    have h := hoeffding_cfg hμ0 hM0 hM (cutW N L) (B := L) hLr (cutW_sq_sum_le N L)
      (v := u / 4) (by positivity)
    refine h.trans (le_of_eq ?_)
    rw [he]
    congr 3
    field_simp
    ring
  have hA : ∑ x, ∑ y, twoWeight V x y * (if u / 4 ≤ |g x| then (1 : ℝ) else 0) ≤ 2 * e := by
    refine le_trans (le_of_eq ?_) hoeff
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, twoWeight_col hV1, hcard]
    ring
  have hB : ∑ x, ∑ y, twoWeight V x y * (if u / 4 ≤ |g y| then (1 : ℝ) else 0) ≤ 2 * e := by
    refine le_trans (le_of_eq ?_) hoeff
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, twoWeight_row hV2, hcard]
    ring
  have hpt : ∀ x y, Set.indicator {x : ℝ | u < |x|} (1 : ℝ → ℝ) (Q x - Q y) ≤
      (if u / 4 ≤ |g x| then (1 : ℝ) else 0) + (if u / 4 ≤ |g y| then (1 : ℝ) else 0) +
        4 / u ^ 2 * (F x - F y) ^ 2 := by
    intro x y
    have hsq : 0 ≤ 4 / u ^ 2 * (F x - F y) ^ 2 := by positivity
    have hi1 : (0 : ℝ) ≤ (if u / 4 ≤ |g x| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hi2 : (0 : ℝ) ≤ (if u / 4 ≤ |g y| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hS : u < |Q x - Q y|
    · rw [Set.indicator_of_mem (show Q x - Q y ∈ {x : ℝ | u < |x|} from hS), Pi.one_apply]
      by_cases h1 : u / 4 ≤ |g x|
      · rw [if_pos h1]; linarith
      by_cases h2 : u / 4 ≤ |g y|
      · rw [if_pos h2]; linarith
      rw [if_neg h1, if_neg h2, zero_add, zero_add]
      have h3 : u / 2 < |F x - F y| := by
        rw [hF, hF]
        rw [not_le] at h1 h2
        have e1 : Q x - Q y = (Q x + g x - (Q y + g y)) - g x + g y := by ring
        have h4 : |Q x - Q y| ≤ |Q x + g x - (Q y + g y)| + |g x| + |g y| := by
          rw [e1]; exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
        linarith
      have h5 : (u / 2) ^ 2 < |F x - F y| ^ 2 := pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
      rw [sq_abs] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [Set.indicator_of_notMem (show Q x - Q y ∉ {x : ℝ | u < |x|} from hS)]
      linarith
  have hmeas : MeasurableSet {x : ℝ | u < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [finiteTransferLaw_colour hH hG hμ, ← integral_indicator_one hmeas, integral_twoLaw,
    integral_twoLaw]
  simp only [smul_eq_mul]
  calc ∑ x, ∑ y, twoWeight V x y * Set.indicator {x : ℝ | u < |x|} 1 (Q x - Q y)
      ≤ ∑ x, ∑ y, (twoWeight V x y * (if u / 4 ≤ |g x| then (1 : ℝ) else 0) +
          twoWeight V x y * (if u / 4 ≤ |g y| then (1 : ℝ) else 0) +
          4 / u ^ 2 * (twoWeight V x y * (F x - F y) ^ 2)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc twoWeight V x y * Set.indicator {x : ℝ | u < |x|} 1 (Q x - Q y)
            ≤ twoWeight V x y * ((if u / 4 ≤ |g x| then (1 : ℝ) else 0) +
              (if u / 4 ≤ |g y| then (1 : ℝ) else 0) + 4 / u ^ 2 * (F x - F y) ^ 2) :=
              mul_le_mul_of_nonneg_left (hpt x y) (twoWeight_nonneg V x y)
          _ = _ := by ring
    _ = (∑ x, ∑ y, twoWeight V x y * (if u / 4 ≤ |g x| then (1 : ℝ) else 0)) +
          (∑ x, ∑ y, twoWeight V x y * (if u / 4 ≤ |g y| then (1 : ℝ) else 0)) +
          4 / u ^ 2 * ∑ x, ∑ y, twoWeight V x y * (F x - F y) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * e + 4 / u ^ 2 * ∑ x, ∑ y, twoWeight V x y * (F x - F y) ^ 2 := by linarith

/-- **Tail bound on the infinite chain** (proof of thm:transfer-moments).  There is `C ≥ 0` depending only on
`d`, and for every nonzero traceless Hermitian `q` there are `M > 0` and `K ≥ 0`, such that for
`t ≥ e`, every integer `L ≥ 1` and every `u > 0`
`P(|J(t)| > u) ≤ 4 exp(-u²/(32M²L)) + K t^{4/3} e^{CΦ(log t)} / (L u²)`. -/
theorem transferLaw_tail (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0),
      ∃ M K : ℝ, 0 < M ∧ 0 ≤ K ∧ ∀ (t : ℝ) (ht : 0 ≤ t), Real.exp 1 ≤ t → ∀ L : ℕ, 0 < L →
        ∀ u : ℝ, 0 < u →
          (transferLaw hH h0 htr t ht : Measure ℝ).real {x : ℝ | u < |x|} ≤
            4 * Real.exp (-(u ^ 2 / (32 * M ^ 2 * L))) +
              K * (t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) / (L * u ^ 2) := by
  obtain ⟨C, hC, hS⟩ := shifted_cut_sum_le hd
  refine ⟨C, hC, fun q hH h0 htr => ?_⟩
  obtain ⟨G, hG, μ, hμ0, hμ⟩ := exists_unitary_real_diag hH htr
  set q' : Matrix (Fin d) (Fin d) ℂ := diagonal fun c => (μ c : ℂ) with hq'
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  have hq'H : q'ᴴ = q' := by
    rw [hq', diagonal_conjTranspose]
    congr 1
  have hq'0 : q' ≠ 0 := by
    intro h
    apply h0
    have e1 : q = Gᴴ * (G * q * Gᴴ) * G := by
      calc q = (Gᴴ * G) * q * (Gᴴ * G) := by rw [hG', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1, hμ, h, Matrix.mul_zero, Matrix.zero_mul]
  have hq'tr : trace q' = 0 := by
    rw [hq', trace_diagonal]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hμ0
  have hχ := chi_pos hq'H hq'0
  have hM0 : (0 : ℝ) < 1 + ∑ c, |μ c| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun c _ => abs_nonneg _)
  have hM : ∀ c, |μ c| ≤ 1 + ∑ c, |μ c| := fun c =>
    (Finset.single_le_sum (f := fun c => |μ c|) (fun c _ => abs_nonneg _) (Finset.mem_univ c)).trans
      (by linarith)
  refine ⟨1 + ∑ c, |μ c|, 8 * chi q' * C, hM0, by positivity, fun t ht hte L hL u hu => ?_⟩
  set S : Set ℝ := {x : ℝ | u < |x|} with hSdef
  have hopen : IsOpen S := isOpen_lt continuous_const continuous_abs
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (finiteTransfer_tendsto hH h0 htr t ht) hopen
  set e := 4 * Real.exp (-(u ^ 2 / (32 * (1 + ∑ c, |μ c|) ^ 2 * L))) with he
  set A := t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) with hA
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le hte
  have hA0 : 0 ≤ A := by positivity
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set m : ℕ → ℝ := fun N => ∫ j, j ^ 2 ∂twoLaw (spinUnitary d (2 * N) (-t))
    (colSum μ (leftW N + cutW N L)) with hm
  have hmlim := tendsto_averaged_cut_second μ hL t
  set mInf := ‖(L : ℂ)⁻¹ • ∑ x ∈ range L, Sh ((x : ℤ) + 1) (Nt q' t)‖ ^ 2 with hmInf
  have hm0 : ∀ N, 0 ≤ m N := fun N => integral_nonneg fun j => sq_nonneg j
  have he0 : 0 ≤ e := by positivity
  have hb : ∀ N, (finiteTransferProb hH N t : Measure ℝ) S ≤
      ENNReal.ofReal (e + 4 / u ^ 2 * m N) := by
    intro N
    have h := finite_tail_le hH hG hμ hμ0 hM0 hM hL t hu (N := N)
    have hfin := finiteTransferLaw_prob hH N t
    change (finiteTransferLaw hH N t) S ≤ _
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (add_nonneg he0 (mul_nonneg (by positivity) (hm0 N)))).2 h
  have hlim : Tendsto (fun N => ENNReal.ofReal (e + 4 / u ^ 2 * m N)) atTop
      (𝓝 (ENNReal.ofReal (e + 4 / u ^ 2 * mInf))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add (hmlim.const_mul _))
  have h1 : (transferLaw hH h0 htr t ht : Measure ℝ) S ≤ ENNReal.ofReal (e + 4 / u ^ 2 * mInf) := by
    refine hport.trans ?_
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hb)
  have hmInf0 : 0 ≤ mInf := sq_nonneg _
  have h2 : (transferLaw hH h0 htr t ht : Measure ℝ).real S ≤ e + 4 / u ^ 2 * mInf :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (add_nonneg he0 (mul_nonneg (by positivity) hmInf0))).1 h1
  have hbound : mInf ≤ chi q' * (2 * C * A) / L := by
    have h := hS q' hq'H hq'0 hq'tr t hte L
    rw [hmInf, norm_smul, mul_pow, norm_inv, Complex.norm_natCast]
    calc ((L : ℝ)⁻¹) ^ 2 * ‖∑ x ∈ range L, Sh ((x : ℤ) + 1) (Nt q' t)‖ ^ 2
        ≤ ((L : ℝ)⁻¹) ^ 2 * (L * (chi q' * (2 * C * t ^ ((4 : ℝ) / 3) *
            Real.exp (C * Phi (Real.log t))))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = chi q' * (2 * C * A) / L := by rw [hA]; field_simp
  calc (transferLaw hH h0 htr t ht : Measure ℝ).real S ≤ e + 4 / u ^ 2 * mInf := h2
    _ ≤ e + 4 / u ^ 2 * (chi q' * (2 * C * A) / L) := by
        have : 0 ≤ 4 / u ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left hbound this]
    _ = e + 8 * chi q' * C * A / (L * u ^ 2) := by field_simp; ring

open scoped Matrix.Norms.L2Operator in
/-- **Exponential moments on the infinite chain** (lem:twomeas-limit (i), (iii) at imaginary
counting field, proof of thm:transfer-moments): `E e^{sJ(t)} ≤ exp(|t| · 2|s|‖q‖e^{2|s|‖q‖})` for every real `s`,
where `‖q‖` is the operator norm. -/
theorem transferLaw_exp_le {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (t : ℝ) (ht : 0 ≤ t) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s * x)) (transferLaw hH h0 htr t ht : Measure ℝ) ∧
      ∫ x, Real.exp (s * x) ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
        Real.exp (|t| * (2 * |s| * ‖q‖ * Real.exp (2 * |s| * ‖q‖))) :=
  weak_limit_moment_bound (finiteTransfer_tendsto hH h0 htr t ht)
    (f := fun x => Real.exp (s * x)) (by fun_prop) (fun x => (Real.exp_pos _).le)
    (fun n => integrable_finiteTransferLaw hH t n _) (fun n => finiteTransferLaw_exp_le hH n s t)

end Kpz.Experiment
