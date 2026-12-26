import Kpz.CurrentBound.Fejer
import Kpz.Rows.Window
import Kpz.Rows.Products

/-!
# Cesàro averages before compression to momentum

For a contraction T on the tracial Hilbert space, compress the average
of its powers. Both the Fejér estimate and the charge defect bound pass
to this compression by weak lower semicontinuity. This argument needs
no assumption that taking the fibre commutes with taking powers.
-/

noncomputable section

open Filter Topology Kpz.Setting Kpz.CurrentBound Kpz.Rows
open scoped InnerProductSpace

namespace Kpz.Fibre

variable {d : ℕ} [NeZero d]

lemma wf_tendsto (M : Hs d →L[ℂ] Hs d) (k : ℝ) (a b : Kf d) :
    Tendsto (wf M k a b) UF (𝓝 ⟪a, fibOp M k b⟫_ℂ) := by
  rw [inner_fibOp]
  exact tendsto_ulim (bdd_wf M k a.2 b.2)

/-- A bound on a vector before compression passes to its weak limit. -/
lemma fibOp_bound (M : Hs d →L[ℂ] Hs d) (k : ℝ) (b : Kf d) {f : ℝ → ℝ} {C : ℝ}
    (hf : Tendsto f UF (𝓝 C))
    (h : ∀ r : ℝ, 0 < r → r < 1 → ‖M (Jz k r b)‖ ≤ f r) :
    ‖fibOp M k b‖ ≤ C := by
  let a := fibOp M k b
  have hc : 0 ≤ C := ge_of_tendsto hf (by
    filter_upwards [UF_le ev_unit] with r hr using (norm_nonneg _).trans (h r hr.1 hr.2))
  by_cases ha : a = 0
  · change ‖a‖ ≤ C; rwa [ha, norm_zero]
  have hle : ‖⟪a, a⟫_ℂ‖ ≤ ‖a‖ * C := by
    refine le_of_tendsto_of_tendsto (wf_tendsto M k a b).norm (hf.const_mul ‖a‖) ?_
    filter_upwards [UF_le ev_unit] with r hr
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_Jz k hr.1.le hr.2 a.2]
    exact mul_le_mul_of_nonneg_left (h r hr.1 hr.2) (norm_nonneg _)
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), pow_two] at hle
  exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr ha)

/-- Fejér's inequality in terms of the fibres of the powers. -/
theorem fibOp_fejer_sq (T : Hs d →L[ℂ] Hs d) (hT : ‖T‖ ≤ 1)
    (k : ℝ) (x : Kf d) (N : ℕ) (hN : 1 ≤ N) :
    ‖fibOp (fejer T N) k x‖ ^ 2 ≤ (N : ℝ)⁻¹ * ‖x‖ ^ 2 +
      2 * (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico 1 N, ‖⟪x, fibOp (T ^ n) k x⟫_ℂ‖ := by
  have h := tendsto_finsetSum (Finset.Ico 1 N) fun n _ => (wf_tendsto (T ^ n) k x x).norm
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine fibOp_bound _ _ _ ((tendsto_const_nhds.add (h.const_mul _)).sqrt) ?_
  intro r hr hr'
  have hb := fejer_bound T hT (Jz k r x) N hN
  rw [norm_Jz k hr.le hr' x.2] at hb
  exact Real.le_sqrt_of_sq_le hb

private lemma fejer_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (y : H) (N : ℕ) (hN : 1 ≤ N) :
    ‖y - fejer T N y‖ ≤ N * ‖y - T y‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : y - fejer T N y = ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (y - (T ^ n) y) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN'.ne'),
      one_smul, fejer_apply]
  have hp (n : ℕ) : ‖y - (T ^ n) y‖ ≤ n * ‖y - T y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, add_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (T y) _).trans (add_le_add le_rfl ?_)
      rw [← map_sub]
      exact (T.le_of_opNorm_le hT _).trans (by rw [one_mul]; exact ih)
  rw [hx, norm_smul, norm_inv, Complex.norm_natCast]
  calc _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (N : ℝ) * ‖y - T y‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (by positivity)
          exact fun n hn => (hp n).trans (by gcongr; exact (Finset.mem_range.mp hn).le)
       _ = _ := by simp [hN'.ne']

/-- The displacement of the compressed average on a unit vector is
controlled by the real part of the one-step matrix element. -/
theorem fibOp_fejer_sub (T : Hs d →L[ℂ] Hs d) (hT : ‖T‖ ≤ 1)
    (k : ℝ) (e : Kf d) (he : ‖e‖ = 1) (N : ℕ) (hN : 1 ≤ N) :
    ‖e - fibOp (fejer T N) k e‖ ≤ N * Real.sqrt (2 * (1 - (⟪e, fibOp T k e⟫_ℂ).re)) := by
  have h : fibOp (1 - fejer T N) k e = e - fibOp (fejer T N) k e := by
    apply eq_sub_iff_add_eq.mpr
    have heq : (1 - fejer T N) + fejer T N = 1 := sub_add_cancel _ _
    have ha := fibOp_add (1 - fejer T N) (fejer T N) k
    rw [heq, fibOp_one] at ha
    exact congrArg (fun M : Kf d →L[ℂ] Kf d => M e) ha.symm
  rw [← h]
  have hlim := (Complex.continuous_re.tendsto _).comp (wf_tendsto T k e e)
  refine fibOp_bound _ _ _ (((hlim.const_sub 1).const_mul 2).sqrt.const_mul (N : ℝ)) ?_
  intro r hr hr'
  rw [sub_apply, one_apply_eq_self]
  refine (fejer_sub_le T hT _ N hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.le_sqrt_of_sq_le (norm_sub_apply_sq_le T hT _ (by rw [norm_Jz k hr.le hr' e.2]; exact he))

end Kpz.Fibre
