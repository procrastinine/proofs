import Kpz.ThermalCorrected.WeightGap

/-!
# A dimension-free estimate for Gibbs expectations

After summing the mixed-basis bound first by rows and then by
columns, normalization by the larger partition function gives
the same Lipschitz constant for every finite system.
-/

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.ThermalState.WeightVariation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K U V : Matrix ι ι ℂ} {β : ℝ}

private theorem column (X : Matrix ι ι ℂ) (j : ι) :
    ∑ i, ‖X i j‖^2 ≤ ‖X‖^2 := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 j 1
  have he := (PiLp.norm_apply_le _ j).trans ((Xᴴ*X).l2_opNorm_mulVec v)
  have hh : ‖(Xᴴ*X) j j‖ ≤ ‖Xᴴ*X‖ := by
    simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using he
  have h := (Complex.re_le_norm _).trans (hh.trans (norm_mul_le ..))
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Matrix.l2_opNorm_conjTranspose,sq] using h

private theorem row_product (X Y : Matrix ι ι ℂ) (i : ι) :
    ∑ j, ‖X i j‖ * ‖Y j i‖ ≤ ‖X‖ * ‖Y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖X i j‖) (fun j => ‖Y j i‖)).trans
  refine mul_le_mul ?_ (column Y i) (by positivity) (sq_nonneg _)
  simpa only [conjTranspose_apply,norm_star,Matrix.l2_opNorm_conjTranspose] using column Xᴴ i

private theorem weighted_product (X Y : Matrix ι ι ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ∑ j, w i * (‖X i j‖ * ‖Y j i‖) ≤ (∑ i, w i) * (‖X‖ * ‖Y‖) := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row_product X Y i) (hw i)

private theorem weighted_trace (X Y W : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (he : ∀ i j, ‖W i j‖ ≤ c*(w i+z j)*‖X i j‖) :
    ‖trace (W*Y)‖ ≤ c*((∑ i, w i)+(∑ j, z j))*(‖X‖*‖Y‖) := by
  rw [trace]
  simp only [diag_apply,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ i, ∑ j, c*(w i+z j)*(‖X i j‖*‖Y j i‖)) ?_ ?_
  · apply sum_le_sum
    intro i _
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he i j) (norm_nonneg _)
  · simp only [mul_assoc, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    simp only [add_mul,sum_add_distrib]
    refine add_le_add (weighted_product _ _ _ hw) ?_
    rw [sum_comm,mul_comm ‖X‖]
    simpa only [mul_comm ‖X _ _‖] using weighted_product Y X _ hz

variable [Nonempty ι]

private theorem rotated_norm (P : Frame H) (Q : Frame K) (Y : Matrix ι ι ℂ) :
    ‖P.Uᴴ * Y * Q.U‖ ≤ ‖Y‖ := by
  refine (norm_mul_le ..).trans ?_
  rw [Kpz.ThermalTransport.Auxiliary.norm_unitary Q.unit,mul_one]
  refine (norm_mul_le ..).trans_eq ?_
  rw [Matrix.l2_opNorm_conjTranspose,Kpz.ThermalTransport.Auxiliary.norm_unitary P.unit,one_mul]

theorem trace_bound (hh : Hᴴ = H) (hk : Kᴴ = K) (β : ℝ) (Y : Matrix ι ι ℂ) :
    ‖trace ((weight H β - weight K β)*Y)‖ ≤
      |β|/2*((partition H β).re+(partition K β).re)*(‖H-K‖*‖Y‖) := by
  obtain ⟨P⟩ := frame hh
  obtain ⟨Q⟩ := frame hk
  have h := weighted_trace _ (Q.Uᴴ*Y*P.U) _ (by positivity) _ _
    (fun i => (P.wpos β i).le) (fun i => (Q.wpos β i).le) (P.gap Q β)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Q.U,Q.co,mul_one,
    trace_mul_cycle,← Matrix.mul_assoc,P.co,one_mul,← P.mass,← Q.mass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (rotated_norm P Q _)
    (rotated_norm Q P _) (norm_nonneg _) (norm_nonneg _)) (by
      have := partition_pos H β hh
      have := partition_pos K β hk
      positivity))

private theorem ordered (hh : Hᴴ = H) (hk : Kᴴ = K) (Y : Matrix ι ι ℂ)
    (he : (partition K β).re ≤ (partition H β).re) :
    ‖gibbs H β Y - gibbs K β Y‖ ≤ 2*|β| *‖H-K‖*‖Y‖ := by
  have hp := partition_pos H β hh
  have hp' := partition_pos K β hk
  let Z := centered K β Y
  have hm : gibbs H β Y - gibbs K β Y =
      trace ((weight H β - weight K β)*Z) / partition H β := by
    have hz : trace (weight K β * Z) = 0 := by
      have hz : gibbs K β Z = 0 := by
        rw [show Z = centered K β Y from rfl,centered,gibbs_sub,gibbs_smul,gibbs_one _ _ hk,mul_one,sub_self]
      exact (div_eq_zero_iff.mp hz).resolve_right (partition_ne_zero K β hk)
    rw [Matrix.sub_mul,trace_sub,hz,sub_zero]
    change _ = gibbs H β Z
    rw [show Z = centered K β Y from rfl,centered,gibbs_sub,gibbs_smul,gibbs_one _ _ hh,mul_one]
  have hZ : ‖Z‖ ≤ 2*‖Y‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one,two_mul]
    exact add_le_add le_rfl (norm_gibbs_le _ _ _ hk)
  rw [hm,norm_div,div_le_iff₀ (norm_pos_iff.mpr (partition_ne_zero H β hh))]
  refine (trace_bound hh hk β Z).trans ?_
  calc
    _ ≤ |β| / 2 * ((partition H β).re + (partition H β).re) * (‖H-K‖ * (2*‖Y‖)) := by
      gcongr
    _ = 2*|β| *‖H-K‖*‖Y‖ * (partition H β).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)

theorem gibbs_lipschitz (hh : Hᴴ = H) (hk : Kᴴ = K) (β : ℝ) (Y : Matrix ι ι ℂ) :
    ‖gibbs H β Y - gibbs K β Y‖ ≤ 2*|β| *‖H-K‖*‖Y‖ := by
  rcases le_total (partition K β).re (partition H β).re with h|h
  · exact ordered hh hk Y h
  · rw [norm_sub_rev,norm_sub_rev H]
    exact ordered hk hh Y h

end Kpz.ThermalState.WeightVariation

